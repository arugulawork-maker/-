/**
 * ============================================================
 *  生体信号ロギングシステム — app.js
 *  Biosignal Logging System for Psychophysiology Experiments
 * ============================================================
 *
 * 概要:
 *   - Polar H10 (BLE) から心拍数 (HR) を受信
 *   - Arduino Leonardo (Web Serial) から皮膚電気活動 (EDA) を受信
 *   - 両デバイスのデータに Date.now() でミリ秒UNIXタイムスタンプを付与
 *   - リアルタイムに波形をCanvas描画・統計表示
 *   - 記録開始〜停止後にCSVをダウンロード
 *
 * CSVフォーマット:
 *   Timestamp(UNIX_ms), Device_Type, Value1, Value2
 *   - HR行:  Value1=心拍数[BPM], Value2=RR間隔[ms] (Polar H10から取得可能な場合)
 *   - EDA行: Value1=ADC生値, Value2=電圧換算値[V] (5V系/1023分解能を想定)
 *
 * 注意:
 *   Web Bluetooth / Web Serial は必ずユーザーのクリックイベント内で
 *   requestDevice() / requestPort() を呼ぶ必要があります（セキュリティ仕様）。
 * ============================================================
 */

'use strict';

// ============================================================
//  グローバル状態管理
// ============================================================

/** @type {BluetoothDevice|null} BLEデバイスオブジェクト */
let polarDevice = null;

/** @type {BluetoothRemoteGATTCharacteristic|null} HR計測Characteristic */
let hrCharacteristic = null;

/**
 * ユーザーが意図的に切断ボタンを押したかどうかのフラグ。
 * true のとき onPolarDisconnected() は自動再接続を行わない。
 * GATT セットアップ中の誤イベント発火で再接続ループに入るのを防ぐ。
 */
let polarUserDisconnected = false;

/**
 * 自動再接続の試行回数上限。
 * Polar H10 は初回ペアリング時に一瞬 gattserverdisconnected を発火することがある。
 */
const MAX_RECONNECT_ATTEMPTS = 5;
let   polarReconnectCount    = 0;

/** @type {SerialPort|null} Web Serial ポートオブジェクト */
let arduinoPort = null;

/** @type {ReadableStreamDefaultReader|null} Serial読み取りリーダー */
let serialReader = null;

/** @type {boolean} シリアル読み取りループの実行フラグ */
let serialReadLoopActive = false;

/** @type {boolean} データ記録中かどうか */
let isRecording = false;

/** @type {number|null} 記録開始時のUNIXタイムスタンプ [ms] */
let recordingStartTime = null;

/** @type {number|null} 経過時間表示用のsetIntervalハンドル */
let elapsedTimer = null;

/**
 * データバッファ
 * 各エントリは { ts: number, device: string, v1: number, v2: number }
 * ts: Date.now() によるUNIXミリ秒タイムスタンプ
 */
let dataBuffer = [];

// 波形描画用の直近サンプル履歴（最大 MAX_WAVE_POINTS 点）
const MAX_WAVE_POINTS = 120;
let hrHistory  = [];   // HR波形データ [BPM]
let edaHistory = [];   // EDA波形データ [ADC生値]

// ============================================================
//  UI要素キャッシュ
// ============================================================
const $  = id => document.getElementById(id);

const ui = {
  // Polar
  cardPolar:        $('card-polar'),
  btnPolar:         $('btn-polar'),
  polarStatus:      $('polar-status'),
  polarStatusText:  $('polar-status-text'),
  // Arduino
  cardArduino:      $('card-arduino'),
  btnArduino:       $('btn-arduino'),
  arduinoStatus:    $('arduino-status'),
  arduinoStatusText:$('arduino-status-text'),
  // 記録
  btnRecord:        $('btn-record'),
  recordIcon:       $('record-icon'),
  recordLabel:      $('record-label'),
  btnCsv:           $('btn-csv'),
  elapsedTime:      $('elapsed-time'),
  startTs:          $('start-ts'),
  hrCount:          $('hr-count'),
  edaCount:         $('eda-count'),
  // モニター
  hrValue:          $('hr-value'),
  hrSublabel:       $('hr-sublabel'),
  edaValue:         $('eda-value'),
  edaSublabel:      $('eda-sublabel'),
  metricHr:         $('metric-hr'),
  metricEda:        $('metric-eda'),
  hrCanvas:         $('hr-canvas'),
  edaCanvas:        $('eda-canvas'),
  // 統計
  statTotal:        $('stat-total'),
  statHrLatest:     $('stat-hr-latest'),
  statEdaLatest:    $('stat-eda-latest'),
  statHrAvg:        $('stat-hr-avg'),
  statEdaAvg:       $('stat-eda-avg'),
  // ログ
  logOutput:        $('log-output'),
  // 時計
  clock:            $('clock'),
};

// ============================================================
//  ロギングユーティリティ
// ============================================================

/**
 * システムログに1行追加
 * @param {string} message  表示メッセージ
 * @param {'info'|'success'|'warning'|'error'|'data'} type ログ種別
 */
function log(message, type = 'info') {
  const now = new Date();
  const ts  = `[${now.toLocaleTimeString('ja-JP', { hour12: false })}]`;
  const line = document.createElement('div');
  line.className = `log-line ${type}`;
  line.textContent = `${ts} ${message}`;
  ui.logOutput.appendChild(line);
  // 自動スクロールして最新行を見せる
  ui.logOutput.scrollTop = ui.logOutput.scrollHeight;
}

/** ログをクリアする（UIボタンから呼ばれる） */
function clearLog() {
  ui.logOutput.innerHTML = '';
  log('ログをクリアしました。', 'info');
}

// ============================================================
//  時計表示
// ============================================================

/** ヘッダーの時計を毎秒更新 */
function updateClock() {
  ui.clock.textContent = new Date().toLocaleTimeString('ja-JP', { hour12: false });
}
setInterval(updateClock, 1000);
updateClock();

// ============================================================
//  デバイスステータス UI ヘルパー
// ============================================================

/**
 * デバイスカードのステータスバッジを更新
 * @param {'polar'|'arduino'} device
 * @param {'disconnected'|'connecting'|'connected'} state
 * @param {string} label 表示テキスト
 */
function setDeviceStatus(device, state, label) {
  const badge    = device === 'polar' ? ui.polarStatus   : ui.arduinoStatus;
  const textElem = device === 'polar' ? ui.polarStatusText : ui.arduinoStatusText;
  const card     = device === 'polar' ? ui.cardPolar     : ui.cardArduino;

  // バッジのクラスをリセットして再付与
  badge.className = `status-badge ${state}`;
  textElem.textContent = label;

  // カードの接続ハイライト
  if (state === 'connected') {
    card.classList.add('connected');
  } else {
    card.classList.remove('connected');
  }
}

// ============================================================
//  記録可否の判定とボタン状態同期
// ============================================================

/** 記録ボタンを有効化できるか判定し、UI同期する */
function syncRecordButton() {
  const canRecord = polarDevice !== null || arduinoPort !== null;
  ui.btnRecord.disabled = !canRecord;
}

// ============================================================
//  ■ Polar H10 — Web Bluetooth API
// ============================================================

/**
 * Polar H10 の接続・切断をトグルする
 * ※ ユーザーのクリックイベントから呼ぶこと（セキュリティ要件）
 */
async function togglePolar() {
  if (polarDevice && polarDevice.gatt.connected) {
    // ----- ユーザーによる明示的切断 -----
    // フラグを立てることで onPolarDisconnected() が自動再接続しないようにする
    polarUserDisconnected = true;
    polarReconnectCount   = 0;
    log('Polar H10 を切断しています…', 'warning');
    try {
      polarDevice.gatt.disconnect();
    } catch (e) { /* 無視 */ }
    // gattserverdisconnected イベントが onPolarDisconnected を呼ぶので、ここでは呼ばない
    return;
  }

  // ----- 接続開始 -----
  if (!navigator.bluetooth) {
    log('このブラウザは Web Bluetooth API に対応していません。Chrome/Edge をご利用ください。', 'error');
    return;
  }

  setDeviceStatus('polar', 'connecting', '接続中…');
  ui.btnPolar.disabled = true;
  polarUserDisconnected = false;
  polarReconnectCount   = 0;
  log('Polar H10 を検索中… ブラウザのデバイス選択ダイアログが開きます。', 'info');

  try {
    // ユーザーに BLE デバイス選択ダイアログを表示。
    //
    // 修正ポイント①:
    //   filters に namePrefix: 'Polar' のみを指定し、
    //   heart_rate サービスは optionalServices にだけ記載する。
    //   filters と optionalServices 両方に同じサービスを重複指定すると
    //   一部の Chrome バージョンで GATT 接続直後に切断が発生することがある。
    polarDevice = await navigator.bluetooth.requestDevice({
      filters: [
        { namePrefix: 'Polar' },           // デバイス名で絞り込み
      ],
      optionalServices: [
        'heart_rate',                      // 0x180D — HR サービス
        'battery_service',                 // 0x180F — バッテリー (将来拡張用)
      ],
    });

    log(`デバイス検出: ${polarDevice.name}`, 'success');

    // 修正ポイント②:
    //   gattserverdisconnected リスナーは requestDevice 直後ではなく、
    //   GATT セットアップが完了した後に登録する。
    //   早期登録するとセットアップ中の内部 BLE 再ネゴシエーションで
    //   誤ってリスナーが発火し、1秒切断のように見える現象が起きる。
    await connectPolarGATT();

  } catch (err) {
    log(`Polar H10 接続エラー: ${err.message}`, 'error');
    setDeviceStatus('polar', 'disconnected', '未接続');
    polarDevice = null;
    ui.btnPolar.disabled = false;
  }
}

/**
 * GATT サーバーへの接続・サービス取得・Notification 有効化を行う。
 * 自動再接続時にも呼び出される共通関数。
 */
async function connectPolarGATT() {
  setDeviceStatus('polar', 'connecting', '接続中…');

  // GATT サーバーに接続
  const server = await polarDevice.gatt.connect();
  log('GATT サーバー接続成功。Heart Rate Service を取得中…', 'info');

  // Heart Rate Service (0x180D) を取得
  const service = await server.getPrimaryService('heart_rate');

  // Heart Rate Measurement Characteristic (0x2A37) を取得
  hrCharacteristic = await service.getCharacteristic('heart_rate_measurement');

  // Notify を有効化して、データを連続受信できるようにする
  await hrCharacteristic.startNotifications();

  // 修正ポイント③:
  //   Notification リスナーを登録する前に、古いリスナーがあれば削除する。
  //   再接続時に同じハンドラが二重登録されるのを防ぐ。
  hrCharacteristic.removeEventListener('characteristicvaluechanged', onHRDataReceived);
  hrCharacteristic.addEventListener('characteristicvaluechanged', onHRDataReceived);

  // 修正ポイント④:
  //   GATT セットアップ完了後に切断イベントリスナーを登録する。
  //   これにより、セットアップ中の内部 BLE 状態変化で誤発火しない。
  polarDevice.removeEventListener('gattserverdisconnected', onPolarDisconnected);
  polarDevice.addEventListener('gattserverdisconnected', onPolarDisconnected);

  polarReconnectCount = 0; // 接続成功したらカウンターをリセット

  setDeviceStatus('polar', 'connected', '接続済み');
  ui.btnPolar.disabled = false;
  ui.btnPolar.innerHTML = '<span>🔴</span> Polar H10 切断';
  ui.hrSublabel.textContent = `${polarDevice.name} — 受信中`;
  log(`Polar H10 接続完了。HR Notification 開始。`, 'success');

  syncRecordButton();
}

/**
 * Polar H10 が切断されたときに呼ばれる（gattserverdisconnected イベントハンドラ）
 *
 * ユーザーが意図的に切断した場合 (polarUserDisconnected=true) は UI をリセットのみ。
 * 意図しない切断の場合 (例: BLE 範囲外、電池切れ) は自動再接続を試みる。
 */
async function onPolarDisconnected() {
  log('Polar H10 から切断イベントを受信。', 'warning');

  if (polarUserDisconnected) {
    // ---- ユーザーが切断ボタンを押した場合 ----
    polarDevice      = null;
    hrCharacteristic = null;
    setDeviceStatus('polar', 'disconnected', '未接続');
    ui.btnPolar.disabled = false;
    ui.btnPolar.innerHTML = '<span>📡</span> Polar H10 接続';
    ui.hrValue.textContent = '—';
    ui.hrValue.classList.add('no-data');
    ui.hrSublabel.textContent = 'Polar H10 未接続';
    ui.metricHr.classList.remove('has-data');
    log('Polar H10 切断完了。', 'warning');
    syncRecordButton();
    return;
  }

  // ---- 意図しない切断: 自動再接続を試みる ----
  polarReconnectCount++;
  if (polarReconnectCount > MAX_RECONNECT_ATTEMPTS) {
    log(`自動再接続が ${MAX_RECONNECT_ATTEMPTS} 回失敗しました。手動で再接続してください。`, 'error');
    polarDevice      = null;
    hrCharacteristic = null;
    setDeviceStatus('polar', 'disconnected', '未接続');
    ui.btnPolar.disabled = false;
    ui.btnPolar.innerHTML = '<span>📡</span> Polar H10 接続';
    ui.hrValue.classList.add('no-data');
    ui.hrSublabel.textContent = 'Polar H10 未接続';
    ui.metricHr.classList.remove('has-data');
    syncRecordButton();
    return;
  }

  log(`自動再接続を試みます… (${polarReconnectCount}/${MAX_RECONNECT_ATTEMPTS})`, 'warning');
  setDeviceStatus('polar', 'connecting', `再接続中 ${polarReconnectCount}/${MAX_RECONNECT_ATTEMPTS}`);

  // 少し待ってから再接続 (Polar H10 のファームウェアが再接続を受け入れるまでの余裕)
  await sleep(1500);

  try {
    await connectPolarGATT();
  } catch (err) {
    log(`再接続失敗: ${err.message}`, 'error');
    // gattserverdisconnected が再度発火するので、次のリトライは自動的に呼ばれる
  }
}

/**
 * 指定ミリ秒待機するユーティリティ
 * @param {number} ms 待機時間 [ms]
 */
function sleep(ms) {
  return new Promise(resolve => setTimeout(resolve, ms));
}

/**
 * Heart Rate Measurement Characteristic からデータを受信したときのハンドラ
 * BLEパケットのバイナリをパースして HR (BPM) と RR間隔 (ms) を取り出す
 *
 * Heart Rate Measurement パケット構造 (BLE Spec):
 *   Byte 0: Flags
 *     bit0 = 0: HR値は UINT8, bit0 = 1: HR値は UINT16
 *     bit4 = 1: RR間隔データあり
 *   Byte 1 (or 1-2): HR値
 *   Byte 2以降: Energy / RR間隔 (1/1024秒単位)
 *
 * @param {Event} event BLE Characteristic Value Changed イベント
 */
function onHRDataReceived(event) {
  // ★ タイムスタンプ付与: データ受信瞬間のブラウザ時刻 [ms]
  const timestamp = Date.now();

  const data  = event.target.value; // DataView
  const flags = data.getUint8(0);

  // bit0: HR値のフォーマット判定
  const isHR16bit = (flags & 0x01) !== 0;
  let hr, byteOffset;

  if (isHR16bit) {
    hr         = data.getUint16(1, true); // リトルエンディアン
    byteOffset = 3;
  } else {
    hr         = data.getUint8(1);
    byteOffset = 2;
  }

  // RR間隔の取得 (bit4 が立っていれば存在)
  // RR間隔は 1/1024秒単位 → ミリ秒変換 = value * 1000 / 1024
  let rrMs = 0;
  const hasRR = (flags & 0x10) !== 0;
  if (hasRR && data.byteLength > byteOffset) {
    // Energy Expended が含まれる場合 (bit3=1) は 2バイトスキップ
    const hasEnergy = (flags & 0x08) !== 0;
    if (hasEnergy) byteOffset += 2;
    if (data.byteLength > byteOffset + 1) {
      const rrRaw = data.getUint16(byteOffset, true);
      rrMs = Math.round(rrRaw * 1000 / 1024);
    }
  }

  // データバッファへ追記（記録中のみ）
  if (isRecording) {
    dataBuffer.push({
      ts:     timestamp,
      device: 'HR_Polar_H10',
      v1:     hr,     // 心拍数 [BPM]
      v2:     rrMs,   // RR間隔 [ms] (0 = データなし)
    });
    updateCounts();
  }

  // UI更新
  updateHRDisplay(hr, rrMs, timestamp);
}

/**
 * HR モニター表示を更新する
 * @param {number} hr 心拍数 [BPM]
 * @param {number} rrMs RR間隔 [ms]
 * @param {number} timestamp UNIX ms
 */
function updateHRDisplay(hr, rrMs, timestamp) {
  ui.hrValue.textContent = hr;
  ui.hrValue.classList.remove('no-data');
  ui.metricHr.classList.add('has-data');
  ui.hrSublabel.textContent = `RR: ${rrMs > 0 ? rrMs + ' ms' : 'N/A'} · ${new Date(timestamp).toLocaleTimeString('ja-JP')}`;

  // 統計バー更新
  ui.statHrLatest.textContent = `${hr} BPM`;

  // 波形履歴に追加（最大 MAX_WAVE_POINTS 点を保持）
  hrHistory.push(hr);
  if (hrHistory.length > MAX_WAVE_POINTS) hrHistory.shift();

  drawWaveform(ui.hrCanvas, hrHistory, getComputedStyle(document.documentElement).getPropertyValue('--hr-color').trim());
  updateStats();
}

// ============================================================
//  ■ Arduino Leonardo — Web Serial API
// ============================================================

/**
 * Arduino Leonardo の接続・切断をトグルする
 * ※ ユーザーのクリックイベントから呼ぶこと（セキュリティ要件）
 */
async function toggleArduino() {
  if (arduinoPort && arduinoPort.readable) {
    // ----- 切断 -----
    log('Arduino を切断しています…', 'warning');
    await disconnectArduino();
    return;
  }

  // ----- 接続開始 -----
  if (!navigator.serial) {
    log('このブラウザは Web Serial API に対応していません。Chrome/Edge をご利用ください。', 'error');
    return;
  }

  setDeviceStatus('arduino', 'connecting', '接続中…');
  ui.btnArduino.disabled = true;
  log('Arduino シリアルポートを選択してください… ブラウザのポート選択ダイアログが開きます。', 'info');

  try {
    // ユーザーにシリアルポート選択ダイアログを表示
    arduinoPort = await navigator.serial.requestPort();
    log('ポート取得成功。オープン中…', 'info');

    // シリアルポートをオープン
    // Arduino Leonardo のデフォルト: 9600 baud, 8N1
    await arduinoPort.open({
      baudRate:   9600,   // Arduinoスケッチと合わせること
      dataBits:   8,
      stopBits:   1,
      parity:     'none',
      flowControl:'none',
    });

    setDeviceStatus('arduino', 'connected', '接続済み');
    ui.btnArduino.innerHTML = '<span>🔴</span> Arduino 切断';
    ui.edaSublabel.textContent = 'Arduino — 受信中';
    log('Arduino Leonardo 接続完了。シリアル読み取り開始。', 'success');

    syncRecordButton();

    // 非同期でシリアル読み取りループを開始
    serialReadLoopActive = true;
    readSerialLoop();

  } catch (err) {
    log(`Arduino 接続エラー: ${err.message}`, 'error');
    setDeviceStatus('arduino', 'disconnected', '未接続');
    arduinoPort = null;
    ui.btnArduino.disabled = false;
  }
}

/**
 * Arduino のシリアル読み取りループ（非同期・行ベース）
 * Arduino側は `Serial.println(value)` で数値を1行ずつ送出する前提。
 * 行バッファリングを自前実装して、不完全なパケットを結合する。
 */
async function readSerialLoop() {
  // テキストデコーダーで UTF-8 変換
  const textDecoder = new TextDecoderStream();
  arduinoPort.readable.pipeTo(textDecoder.writable);
  const reader = textDecoder.readable.getReader();
  serialReader = reader;

  let lineBuffer = ''; // 行の途中データを保持するバッファ

  try {
    while (serialReadLoopActive) {
      const { value, done } = await reader.read();
      if (done) break;

      // ★ タイムスタンプ付与: チャンク受信瞬間のブラウザ時刻 [ms]
      //    注: シリアルはバースト受信の可能性があるため、
      //        1行ごとに個別のタイムスタンプを付与するのが理想だが、
      //        行分割後にタイムスタンプを付けることでミリ秒精度を維持する。
      const chunkTimestamp = Date.now();

      lineBuffer += value;
      const lines = lineBuffer.split('\n');

      // 最後の要素は改行前の不完全なデータなのでバッファに戻す
      lineBuffer = lines.pop();

      for (const line of lines) {
        const trimmed = line.trim();
        if (trimmed === '') continue;

        // Arduino が送る形式を解析する
        // 形式1: 単一数値  "512\r\n"  → ADC生値 (EDAのみ)
        // 形式2: カンマ区切り "512,2.50\r\n" → ADC生値, 電圧換算値
        processSerialLine(trimmed, chunkTimestamp);
      }
    }
  } catch (err) {
    if (serialReadLoopActive) {
      log(`シリアル読み取りエラー: ${err.message}`, 'error');
    }
  } finally {
    reader.releaseLock();
  }
}

/**
 * シリアルから受信した1行を解析してデータバッファに追加
 * @param {string} line  受信テキスト（トリム済み）
 * @param {number} ts    受信タイムスタンプ [ms]
 */
function processSerialLine(line, ts) {
  let adcRaw  = NaN;
  let voltage = NaN;

  // カンマ区切りで複数値が来る場合 ("ADC,電圧")
  if (line.includes(',')) {
    const parts = line.split(',');
    adcRaw  = parseFloat(parts[0]);
    voltage = parseFloat(parts[1]);
  } else {
    // 単一数値の場合 ADC生値として解釈
    adcRaw = parseFloat(line);
    // 5V / 10bit (0-1023) のArduinoを想定して電圧変換
    voltage = (adcRaw / 1023.0) * 5.0;
  }

  // 数値でなければスキップ（ゴミデータ除去）
  if (isNaN(adcRaw)) {
    log(`不正なシリアルデータをスキップ: "${line}"`, 'warning');
    return;
  }

  // データバッファへ追記（記録中のみ）
  if (isRecording) {
    dataBuffer.push({
      ts,
      device: 'EDA_Arduino_Leonardo',
      v1:     adcRaw,              // ADC 生値 (0-1023)
      v2:     voltage.toFixed(4),  // 電圧換算値 [V] (小数4桁)
    });
    updateCounts();
  }

  // UI更新
  updateEDADisplay(adcRaw, voltage, ts);
}

/**
 * EDA モニター表示を更新する
 * @param {number} adcRaw  ADC 生値
 * @param {number} voltage 電圧 [V]
 * @param {number} timestamp UNIX ms
 */
function updateEDADisplay(adcRaw, voltage, timestamp) {
  ui.edaValue.textContent = adcRaw;
  ui.edaValue.classList.remove('no-data');
  ui.metricEda.classList.add('has-data');
  ui.edaSublabel.textContent = `${voltage.toFixed(3)} V · ${new Date(timestamp).toLocaleTimeString('ja-JP')}`;

  // 統計バー更新
  ui.statEdaLatest.textContent = `${adcRaw} (${voltage.toFixed(2)}V)`;

  // 波形履歴に追加
  edaHistory.push(adcRaw);
  if (edaHistory.length > MAX_WAVE_POINTS) edaHistory.shift();

  drawWaveform(ui.edaCanvas, edaHistory, getComputedStyle(document.documentElement).getPropertyValue('--eda-color').trim());
  updateStats();
}

/**
 * Arduino を切断する
 */
async function disconnectArduino() {
  serialReadLoopActive = false;

  try {
    if (serialReader) {
      await serialReader.cancel();
      serialReader = null;
    }
  } catch (e) { /* リリース済みの場合は無視 */ }

  try {
    if (arduinoPort) {
      await arduinoPort.close();
    }
  } catch (e) { /* 無視 */ }

  arduinoPort = null;

  setDeviceStatus('arduino', 'disconnected', '未接続');
  ui.btnArduino.disabled = false;
  ui.btnArduino.innerHTML = '<span>🔌</span> Arduino 接続';
  ui.edaValue.textContent = '—';
  ui.edaValue.classList.add('no-data');
  ui.edaSublabel.textContent = 'Arduino 未接続';
  ui.metricEda.classList.remove('has-data');

  log('Arduino Leonardo が切断されました。', 'warning');
  syncRecordButton();
}

// ============================================================
//  ■ 記録 開始 / 停止
// ============================================================

/**
 * データ記録の開始/停止をトグルする
 */
function toggleRecording() {
  if (!isRecording) {
    startRecording();
  } else {
    stopRecording();
  }
}

/**
 * 記録を開始する
 */
function startRecording() {
  // バッファをクリアして新規記録
  dataBuffer = [];
  isRecording = true;
  recordingStartTime = Date.now();

  // UI更新
  ui.btnRecord.classList.add('recording');
  ui.recordIcon.textContent  = '⏹';
  ui.recordLabel.textContent = '記録停止';
  ui.startTs.textContent = recordingStartTime.toString();
  ui.hrCount.textContent  = '0';
  ui.edaCount.textContent = '0';
  ui.btnCsv.disabled = true; // 記録中はCSVダウンロード不可

  // 経過時間カウンター開始
  elapsedTimer = setInterval(updateElapsedTime, 1000);

  log(`★ 記録開始 — 開始タイムスタンプ: ${recordingStartTime} ms`, 'success');
}

/**
 * 記録を停止する
 */
function stopRecording() {
  isRecording = false;
  clearInterval(elapsedTimer);

  // UI更新
  ui.btnRecord.classList.remove('recording');
  ui.recordIcon.textContent  = '⏺';
  ui.recordLabel.textContent = '記録開始';
  ui.btnCsv.disabled = dataBuffer.length === 0;

  const totalSamples = dataBuffer.length;
  log(`■ 記録停止 — 総サンプル数: ${totalSamples}`, 'success');

  if (totalSamples > 0) {
    log(`  CSVダウンロードボタンを押すとデータを保存できます。`, 'info');
  }
}

/**
 * 経過時間表示を更新（毎秒呼ばれる）
 */
function updateElapsedTime() {
  if (!recordingStartTime) return;
  const elapsed = Math.floor((Date.now() - recordingStartTime) / 1000);
  const h = Math.floor(elapsed / 3600).toString().padStart(2, '0');
  const m = Math.floor((elapsed % 3600) / 60).toString().padStart(2, '0');
  const s = (elapsed % 60).toString().padStart(2, '0');
  ui.elapsedTime.textContent = `${h}:${m}:${s}`;
}

/**
 * HR/EDAサンプル数カウントをUIに反映
 */
function updateCounts() {
  const hrSamples  = dataBuffer.filter(d => d.device.startsWith('HR')).length;
  const edaSamples = dataBuffer.filter(d => d.device.startsWith('EDA')).length;
  ui.hrCount.textContent   = hrSamples;
  ui.edaCount.textContent  = edaSamples;
  ui.statTotal.textContent = dataBuffer.length;
}

// ============================================================
//  ■ 統計計算
// ============================================================

/** 直近60秒のデータを基に HR/EDA 平均を計算してUIに反映 */
function updateStats() {
  const now = Date.now();
  const window60s = 60 * 1000;

  const recentHR  = dataBuffer.filter(d => d.device.startsWith('HR')  && (now - d.ts) <= window60s).map(d => d.v1);
  const recentEDA = dataBuffer.filter(d => d.device.startsWith('EDA') && (now - d.ts) <= window60s).map(d => Number(d.v1));

  if (recentHR.length > 0) {
    const avg = (recentHR.reduce((a, b) => a + b, 0) / recentHR.length).toFixed(1);
    ui.statHrAvg.textContent = `${avg} BPM`;
  }

  if (recentEDA.length > 0) {
    const avg = (recentEDA.reduce((a, b) => a + b, 0) / recentEDA.length).toFixed(1);
    ui.statEdaAvg.textContent = avg;
  }

  ui.statTotal.textContent = dataBuffer.length;
}

// ============================================================
//  ■ Canvas 波形描画
// ============================================================

/**
 * ミニ波形をCanvasに描画する
 * @param {HTMLCanvasElement} canvas 対象Canvas要素
 * @param {number[]}          data   描画する数値配列（最新が末尾）
 * @param {string}            color  線の色 (CSS カラー文字列)
 */
function drawWaveform(canvas, data, color) {
  // Canvas の実ピクセルサイズをCSSサイズに合わせる（Retinaディスプレイ対応）
  const dpr = window.devicePixelRatio || 1;
  const cssW = canvas.clientWidth;
  const cssH = canvas.clientHeight;

  if (canvas.width  !== cssW * dpr) canvas.width  = cssW * dpr;
  if (canvas.height !== cssH * dpr) canvas.height = cssH * dpr;

  const ctx = canvas.getContext('2d');
  ctx.scale(dpr, dpr); // 毎回スケールをリセット（再描画のため clearRect 後に）

  // クリア
  ctx.clearRect(0, 0, cssW, cssH);

  if (data.length < 2) return;

  // データの最大・最小を求めて正規化（ゼロ割防止）
  const min = Math.min(...data);
  const max = Math.max(...data);
  const range = max - min || 1;

  const padding = 6; // 上下余白 [px]
  const stepX = cssW / (data.length - 1);

  // グラデーション塗り
  const grad = ctx.createLinearGradient(0, 0, 0, cssH);
  grad.addColorStop(0, color + '50'); // 半透明
  grad.addColorStop(1, color + '05');

  // ラインパス生成
  ctx.beginPath();
  ctx.moveTo(0, cssH - padding - ((data[0] - min) / range) * (cssH - padding * 2));
  for (let i = 1; i < data.length; i++) {
    const x = i * stepX;
    const y = cssH - padding - ((data[i] - min) / range) * (cssH - padding * 2);
    ctx.lineTo(x, y);
  }

  // 塗りつぶし領域
  ctx.lineTo(cssW, cssH);
  ctx.lineTo(0, cssH);
  ctx.closePath();
  ctx.fillStyle = grad;
  ctx.fill();

  // 折れ線
  ctx.beginPath();
  ctx.moveTo(0, cssH - padding - ((data[0] - min) / range) * (cssH - padding * 2));
  for (let i = 1; i < data.length; i++) {
    const x = i * stepX;
    const y = cssH - padding - ((data[i] - min) / range) * (cssH - padding * 2);
    ctx.lineTo(x, y);
  }
  ctx.strokeStyle = color;
  ctx.lineWidth = 1.5;
  ctx.lineJoin  = 'round';
  ctx.stroke();

  // Canvasスケールリセット（次の描画のため）
  ctx.setTransform(1, 0, 0, 1, 0, 0);
}

// ============================================================
//  ■ CSV ダウンロード
// ============================================================

/**
 * バッファ内の全データを CSV 形式でダウンロードする
 *
 * CSV カラム定義:
 *   Timestamp(UNIX_ms) : Date.now() によるUNIXタイムスタンプ [ミリ秒]
 *   Device_Type        : 'HR_Polar_H10' または 'EDA_Arduino_Leonardo'
 *   Value1             : HR → 心拍数[BPM], EDA → ADC生値(0-1023)
 *   Value2             : HR → RR間隔[ms] (0=なし), EDA → 電圧換算値[V]
 *
 * Python での読み込み例:
 *   import pandas as pd
 *   df = pd.read_csv('biosignal_XXX.csv')
 *   df['datetime'] = pd.to_datetime(df['Timestamp(UNIX_ms)'], unit='ms', utc=True)
 *   hr_df  = df[df['Device_Type'] == 'HR_Polar_H10']
 *   eda_df = df[df['Device_Type'] == 'EDA_Arduino_Leonardo']
 */
function downloadCSV() {
  if (dataBuffer.length === 0) {
    log('ダウンロードするデータがありません。まず記録を行ってください。', 'warning');
    return;
  }

  // ヘッダー行
  const header = 'Timestamp(UNIX_ms),Device_Type,Value1,Value2';

  // データ行をタイムスタンプ昇順にソートして CSV 化
  const rows = dataBuffer
    .slice() // 元配列を変更しないようコピー
    .sort((a, b) => a.ts - b.ts)
    .map(d => `${d.ts},${d.device},${d.v1},${d.v2}`);

  const csvContent = [header, ...rows].join('\n');

  // BOM付きUTF-8 (Excel で文字化けしないように)
  const bom  = '\uFEFF';
  const blob = new Blob([bom + csvContent], { type: 'text/csv;charset=utf-8;' });
  const url  = URL.createObjectURL(blob);

  // ダウンロードリンクを動的生成してクリック
  const dateStr = new Date().toISOString().replace(/[:.]/g, '-').slice(0, 19);
  const filename = `biosignal_${dateStr}.csv`;

  const link = document.createElement('a');
  link.href     = url;
  link.download = filename;
  document.body.appendChild(link);
  link.click();
  document.body.removeChild(link);

  // ObjectURL を解放してメモリリーク防止
  setTimeout(() => URL.revokeObjectURL(url), 5000);

  log(`CSV ダウンロード完了: ${filename} (${rows.length}行)`, 'success');
}

// ============================================================
//  初期化
// ============================================================

/** アプリ起動時の初期化処理 */
function init() {
  log('生体信号ロギングシステム 起動。', 'success');
  log('Polar H10 接続ボタン または Arduino 接続ボタンを押してください。', 'info');

  // Web Bluetooth / Serial の対応チェック
  if (!navigator.bluetooth) {
    log('⚠ Web Bluetooth API 非対応ブラウザです。HR取得不可。', 'warning');
  }
  if (!navigator.serial) {
    log('⚠ Web Serial API 非対応ブラウザです。EDA取得不可。', 'warning');
  }
}

init();
