/*
 * 미국 뉴스 · 한국 업종 대시보드 — 대화형 로그 봉차트 (외부 라이브러리 없음, Canvas 2D + 자체 JS)
 *
 * - 데이터: window.MARKET_CHARTS (charts-data.js, Yahoo Finance 실제 일/주/월 OHLCV)
 * - 기능: 일/주/월 · 로그/선형 · 확대/축소 · 드래그 스크롤 · 크로스헤어 툴팁
 *         보조지표 추가/삭제(MA·볼린저밴드·지지저항 / 거래량·BOT·RSI·MACD)
 *         기준선(현재가·편입가·목표·손절·지지·저항 자동 + 사용자 커스텀, 종목별 localStorage 저장)
 *         다른 티커 수익률(%) 정규화 오버레이 비교 · 자동 차트 분석 패널
 * - BOT 지표(자체 복합 추세·돌파): 0.40×추세(EMA12/26 배열) + 0.30×모멘텀(RSI14) + 0.30×돌파(20봉 고저 위치·거래량 배수)
 *         → 0~100 BOT Score. 60 상향 돌파 ▲BUY, 40 하향 이탈 ▼SELL. 70↑ 매수추세·과열, 30↓ 침체.
 */
(function () {
  "use strict";

  var CD = window.MARKET_CHARTS;
  if (!CD || !CD.symbols) {
    window.MARKET_CHART_VIEWER = {
      available: false,
      open: function () { return false; },
      close: function () {},
      isOpen: function () { return false; },
      getState: function () { return { available: false, open: false }; }
    };
    return;
  }

  var SYMS = CD.symbols;
  // 표시 순서: charts-data.js의 order(수집 유니버스 순서). 없으면 객체 키 순서.
  // (한국 종목 코드 중 0으로 시작하지 않는 105560·207940·263860·373220은 JS 객체 키 순서에서 앞으로 튀므로 order를 쓴다)
  var SYMBOL_ORDER = (CD.order && CD.order.length) ? CD.order.filter(function (id) { return !!SYMS[id]; }) : Object.keys(SYMS);
  var GROUP_LABEL = { index: "시장·지수", crypto: "코인", kr: "한국종목", us: "미국종목" };
  var GROUP_ORDER = ["index", "crypto", "kr", "us"];
  var PROVIDER_LABEL = { naver: "Naver Finance", cnbc: "CNBC", coinbase: "Coinbase", stockanalysis: "stockanalysis.com" };
  var TF_LABEL = { day: "일봉", week: "주봉", month: "월봉" };
  var TF_DEF = { day: 60, week: 40, month: 30 };
  var TF_MIN = 12;
  var SUB_ORDER = ["vol", "bot", "rsi", "macd"];
  var OVER_ORDER = ["ma", "bb", "sr"];
  var IND_META = [
    { id: "ma", label: "MA 5·20·60·120", kind: "overlay", color: "#FBBF24", def: false },
    { id: "bb", label: "볼린저밴드 (20,2)", kind: "overlay", color: "#A78BFA", def: false },
    { id: "sr", label: "지지·저항선", kind: "overlay", color: "#4ADE80", def: false },
    { id: "vol", label: "거래량", kind: "sub", color: "#94A3B8", def: true },
    { id: "bot", label: "BOT 지표", kind: "sub", color: "#38BDF8", def: true },
    { id: "rsi", label: "RSI (14)", kind: "sub", color: "#FBBF24", def: false },
    { id: "macd", label: "MACD (12,26,9)", kind: "sub", color: "#60A5FA", def: false }
  ];
  var IND_BY = {};
  (function () { for (var i = 0; i < IND_META.length; i++) IND_BY[IND_META[i].id] = IND_META[i]; })();
  var CMP_COLORS = ["#FBBF24", "#F472B6", "#4ADE80", "#A78BFA", "#FB923C", "#22D3EE"];
  var MONO = "JetBrains Mono, ui-monospace, Menlo, monospace";
  var SANS = "Pretendard, system-ui, sans-serif";
  var COL = {
    up: "#F0455A", down: "#3B82F6", grid: "rgba(148,163,184,0.12)", axis: "#94A3B8",
    text: "#E2E8F0", bright: "#F8FAFC", quiet: "#94A3B8", accent: "#38BDF8",
    ma5: "#FBBF24", ma20: "#38BDF8", ma60: "#A78BFA", ma120: "#4ADE80",
    bb: "#A78BFA", sup: "#4ADE80", res: "#FF6B7A",
    price: "#38BDF8", entry: "#60A5FA", target: "#4ADE80", stop: "#F87171", custom: "#FDE68A"
  };

  /* ======================================================
   * 상태
   * ====================================================== */
  var state = {
    open: false,
    key: null,
    tf: "day",
    log: true,
    refOn: true,
    ind: { ma: false, bb: false, sr: false, vol: true, bot: true, rsi: false, macd: false },
    compare: [],
    start: 0,
    count: 60,
    hover: -1,
    pickerFilter: "",
    lastTip: ""
  };
  var memRefs = {};
  var refSeq = 1;
  var compCache = {};
  var drag = null;
  var pointers = {};
  var pinch = null;

  /* ======================================================
   * 공용 유틸
   * ====================================================== */
  function $(id) { return document.getElementById(id); }

  function el(tag, cls, text) {
    var e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined && text !== null) e.textContent = text;
    return e;
  }

  function clear(node) {
    while (node && node.firstChild) node.removeChild(node.firstChild);
  }

  function clamp(v, a, b) { return v < a ? a : (v > b ? b : v); }

  function lsGet(k) {
    try { if (typeof localStorage !== "undefined" && localStorage) return localStorage.getItem(k); } catch (e) { /* ignore */ }
    return null;
  }
  function lsSet(k, v) {
    try { if (typeof localStorage !== "undefined" && localStorage) localStorage.setItem(k, v); } catch (e) { /* ignore */ }
  }

  /* ======================================================
   * ⭐ 관심종목 공유 저장소 (localStorage us_kr_watchlist_v1)
   *   - 값: 심볼 id 배열 JSON (기본은 비어 있음 — 페이지가 로드 때 쓰지 않는다)
   *   - 페이지(index.html)는 window.MARKET_WATCHLIST 로 읽고 구독한다
   * ====================================================== */
  var WATCH_KEY = "us_kr_watchlist_v1";
  var watchSubs = [];

  function readWatchlist() {
    var raw = lsGet(WATCH_KEY);
    if (!raw) return [];
    var arr;
    try { arr = JSON.parse(raw); } catch (e) { return []; }
    if (!arr || Object.prototype.toString.call(arr) !== "[object Array]") return [];
    var out = [];
    for (var i = 0; i < arr.length; i++) {
      var id = String(arr[i]);
      if (SYMS[id] && out.indexOf(id) < 0) out.push(id);
    }
    return out;
  }

  function notifyWatch(arr) {
    for (var i = 0; i < watchSubs.length; i++) {
      try { watchSubs[i](arr); } catch (e) { /* ignore */ }
    }
  }

  function writeWatchlist(arr) {
    lsSet(WATCH_KEY, JSON.stringify(arr));
    notifyWatch(arr);
  }

  function watchHas(key) { return readWatchlist().indexOf(key) >= 0; }

  function watchAdd(key) {
    if (!SYMS[key]) return false;
    var arr = readWatchlist();
    if (arr.indexOf(key) < 0) {
      arr.push(key);
      writeWatchlist(arr);
    }
    return true;
  }

  function watchRemove(key) {
    var arr = readWatchlist(), idx = arr.indexOf(key);
    if (idx < 0) return false;
    arr.splice(idx, 1);
    writeWatchlist(arr);
    return true;
  }

  function watchToggle(key) {
    if (!SYMS[key]) return false;
    if (watchHas(key)) { watchRemove(key); return false; }
    watchAdd(key);
    return true;
  }

  function renderWatchToggle() {
    var btn = $("chart-watch");
    if (!btn) return;
    var on = !!(state.key && watchHas(state.key));
    var name = state.key && SYMS[state.key] ? SYMS[state.key].name : "";
    btn.className = "chart-watch-btn" + (on ? " is-on" : "");
    btn.textContent = on ? "★ 관심종목 해제" : "⭐ 관심종목 추가";
    btn.setAttribute("aria-pressed", on ? "true" : "false");
    btn.setAttribute("aria-label", (name ? name + " " : "") + (on ? "관심종목에서 해제" : "관심종목에 추가"));
  }

  watchSubs.push(function () { renderWatchToggle(); });

  window.MARKET_WATCHLIST = {
    key: WATCH_KEY,
    list: readWatchlist,
    has: watchHas,
    add: watchAdd,
    remove: watchRemove,
    toggle: watchToggle,
    subscribe: function (fn) { if (typeof fn === "function") watchSubs.push(fn); }
  };

  function fmtNum(v, dec) {
    if (v === null || v === undefined || !isFinite(v)) return "–";
    var d = dec === undefined ? 2 : dec;
    var neg = v < 0;
    var s = Math.abs(v).toFixed(d);
    var parts = s.split(".");
    parts[0] = parts[0].replace(/\B(?=(\d{3})+(?!\d))/g, ",");
    return (neg ? "-" : "") + parts.join(".");
  }

  function fmtPrice(v, s) { return fmtNum(v, s && s.dec !== undefined ? s.dec : 2); }

  function fmtFlex(v) {
    if (v === null || v === undefined || !isFinite(v)) return "–";
    var a = Math.abs(v);
    if (a >= 100) return fmtNum(v, 1);
    if (a >= 1) return fmtNum(v, 2);
    return fmtNum(v, 4);
  }

  function fmtSigned(v, dec, suffix) {
    if (v === null || v === undefined || !isFinite(v)) return "–";
    return (v > 0 ? "+" : "") + fmtNum(v, dec === undefined ? 2 : dec) + (suffix || "");
  }

  function compactNum(v) {
    var a = Math.abs(v);
    if (a >= 1e12) return (v / 1e12).toFixed(2) + "T";
    if (a >= 1e9) return (v / 1e9).toFixed(2) + "B";
    if (a >= 1e6) return (v / 1e6).toFixed(2) + "M";
    if (a >= 1e3) return (v / 1e3).toFixed(1) + "K";
    return String(Math.round(v));
  }

  function pad2(n) { return (n < 10 ? "0" : "") + n; }

  function fmtDateFull(t) {
    var s = String(t);
    return s.slice(0, 4) + "-" + s.slice(4, 6) + "-" + s.slice(6, 8);
  }
  function fmtDateAxis(t, tf) {
    var s = String(t);
    if (tf === "month") return s.slice(0, 4) + "." + s.slice(4, 6);
    if (tf === "week") return s.slice(2, 4) + "." + s.slice(4, 6) + "." + s.slice(6, 8);
    return s.slice(4, 6) + "." + s.slice(6, 8);
  }

  function firstNum(s) {
    var m = String(s === null || s === undefined ? "" : s).replace(/,/g, "").match(/-?\d+(?:\.\d+)?/);
    return m ? parseFloat(m[0]) : null;
  }

  function symbolIds(group) {
    var out = [];
    for (var i = 0; i < SYMBOL_ORDER.length; i++) {
      var id = SYMBOL_ORDER[i];
      if (!SYMS[id]) continue;
      if (!group || SYMS[id].group === group) out.push(id);
    }
    return out;
  }

  function tfKey(tf) { return tf === "week" ? "weekly" : (tf === "month" ? "monthly" : "daily"); }

  function seriesOf(key, tf) {
    var s = SYMS[key];
    if (!s) return null;
    var d = s[tfKey(tf)];
    if (!d || !d.t || d.t.length < 5) return null;
    return d;
  }

  /* ======================================================
   * 지표 계산 (SMA / EMA / RSI / MACD / 볼린저 / BOT)
   * ====================================================== */
  function sma(arr, n) {
    var out = new Array(arr.length), sum = 0;
    for (var i = 0; i < arr.length; i++) {
      sum += arr[i];
      if (i >= n) sum -= arr[i - n];
      out[i] = i >= n - 1 ? sum / n : null;
    }
    return out;
  }

  function emaArr(arr, n) {
    var out = new Array(arr.length), k = 2 / (n + 1), prev = null;
    for (var i = 0; i < arr.length; i++) {
      prev = prev === null ? arr[i] : arr[i] * k + prev * (1 - k);
      out[i] = prev;
    }
    return out;
  }

  function rsiArr(closes, n) {
    var len = closes.length, out = new Array(len), i;
    for (i = 0; i < len; i++) out[i] = null;
    if (len <= n) return out;
    var gain = 0, loss = 0, ch;
    for (i = 1; i <= n; i++) { ch = closes[i] - closes[i - 1]; if (ch > 0) gain += ch; else loss -= ch; }
    var ag = gain / n, al = loss / n;
    out[n] = al === 0 ? 100 : 100 - 100 / (1 + ag / al);
    for (i = n + 1; i < len; i++) {
      ch = closes[i] - closes[i - 1];
      var g = ch > 0 ? ch : 0, l = ch < 0 ? -ch : 0;
      ag = (ag * (n - 1) + g) / n;
      al = (al * (n - 1) + l) / n;
      out[i] = al === 0 ? 100 : 100 - 100 / (1 + ag / al);
    }
    return out;
  }

  function bollinger(closes, n, k) {
    var mid = sma(closes, n), up = new Array(closes.length), low = new Array(closes.length);
    for (var i = 0; i < closes.length; i++) {
      if (mid[i] === null) { up[i] = null; low[i] = null; continue; }
      var sum = 0;
      for (var j = i - n + 1; j <= i; j++) { var dlt = closes[j] - mid[i]; sum += dlt * dlt; }
      var sd = Math.sqrt(sum / n);
      up[i] = mid[i] + k * sd;
      low[i] = mid[i] - k * sd;
    }
    return { mid: mid, up: up, low: low };
  }

  function getComputed(key, tf) {
    var ck = key + "|" + tf;
    if (compCache[ck]) return compCache[ck];
    var d = SYMS[key][tfKey(tf)], closes = d.c, n = closes.length, i, j;
    var e12 = emaArr(closes, 12), e26 = emaArr(closes, 26);
    var macd = new Array(n), signal = new Array(n), hist = new Array(n);
    for (i = 0; i < n; i++) macd[i] = e12[i] - e26[i];
    var sigE = emaArr(macd, 9);
    for (i = 0; i < n; i++) { signal[i] = sigE[i]; hist[i] = macd[i] - signal[i]; }
    var rsi = rsiArr(closes, 14);

    // ---- BOT 지표: 복합 추세·돌파 0~100 ----
    var score = new Array(n), detail = new Array(n);
    for (i = 0; i < n; i++) {
      var hi20 = -Infinity, lo20 = Infinity, vs = 0, vc = 0;
      for (j = Math.max(0, i - 19); j <= i; j++) {
        if (d.h[j] > hi20) hi20 = d.h[j];
        if (d.l[j] < lo20) lo20 = d.l[j];
        if (d.v && d.v[j] > 0) { vs += d.v[j]; vc++; }
      }
      var pos = hi20 > lo20 ? (closes[i] - lo20) / (hi20 - lo20) : 0.5;
      var vAvg = vc ? vs / vc : 0;
      var volRatio = (vAvg > 0 && d.v && d.v[i] > 0) ? d.v[i] / vAvg : 1;
      var trendRaw = e26[i] ? (e12[i] - e26[i]) / e26[i] : 0;
      var trendScore = clamp(50 + (trendRaw / 0.03) * 50, 0, 100);
      var momScore = rsi[i] === null || rsi[i] === undefined ? 50 : rsi[i];
      var breakScore = clamp(pos * 100 + clamp((volRatio - 1) * 25, -25, 25), 0, 100);
      var sc = clamp(0.40 * trendScore + 0.30 * momScore + 0.30 * breakScore, 0, 100);
      score[i] = Math.round(sc * 10) / 10;
      detail[i] = { pos: pos, volRatio: volRatio, trendScore: trendScore, momScore: momScore, breakScore: breakScore };
    }
    var sigs = [];
    for (i = 1; i < n; i++) {
      var rv = rsi[i] === null || rsi[i] === undefined ? 50 : rsi[i];
      var posPct = Math.round(detail[i].pos * 100);
      var align = e12[i] >= e26[i] ? "EMA12>EMA26" : "EMA12<EMA26";
      if (score[i - 1] < 60 && score[i] >= 60) {
        sigs.push({ i: i, type: "BUY", score: score[i], text: "BOT 60 상향 돌파(40→30 가중 중 추세·돌파 우위) · " + align + " · RSI " + rv.toFixed(1) + " · 20봉 고가권 " + posPct + "% · 거래량 " + detail[i].volRatio.toFixed(2) + "배" });
      } else if (score[i - 1] >= 40 && score[i] < 40) {
        sigs.push({ i: i, type: "SELL", score: score[i], text: "BOT 40 하향 이탈 · " + align + " · RSI " + rv.toFixed(1) + " · 20봉 고가권 " + posPct + "% · 거래량 " + detail[i].volRatio.toFixed(2) + "배" });
      }
    }

    var out = {
      ma5: sma(closes, 5), ma20: sma(closes, 20), ma60: sma(closes, 60), ma120: sma(closes, 120),
      bb: bollinger(closes, 20, 2),
      rsi: rsi,
      macd: { macd: macd, signal: signal, hist: hist },
      bot: { score: score, detail: detail, e12: e12, e26: e26, signals: sigs }
    };
    compCache[ck] = out;
    return out;
  }

  function lastVal(arr) {
    for (var i = arr.length - 1; i >= 0; i--) if (arr[i] !== null && arr[i] !== undefined) return arr[i];
    return null;
  }

  function levelsOf(d, n) {
    var len = d.t.length, hi = -Infinity, lo = Infinity;
    for (var i = Math.max(0, len - n); i < len; i++) {
      if (d.h[i] > hi) hi = d.h[i];
      if (d.l[i] < lo) lo = d.l[i];
    }
    return { high: hi, low: lo };
  }

  /* ======================================================
   * 추천주(picks) 연결 · 자동 기준선
   * ====================================================== */
  function findPick(sym) {
    var md = window.MARKET_DASHBOARD;
    if (!md || !md.picks || !sym || !sym.code || sym.group !== "kr") return null;
    var groups = ["longTerm", "swing", "shortTerm"];
    for (var g = 0; g < groups.length; g++) {
      var arr = md.picks[groups[g]] || [];
      for (var i = 0; i < arr.length; i++) {
        var p = arr[i];
        if (p && String(p.code || "").toLowerCase() === String(sym.code).toLowerCase()) return p;
      }
    }
    return null;
  }

  function autoRefLines(key, tf, an) {
    var s = SYMS[key], out = [];
    if (!an) return out;
    out.push({ kind: "price", price: an.close, label: "현재가 " + fmtPrice(an.close, s), color: COL.price });
    var pick = findPick(s);
    if (pick) {
      var ep = firstNum(pick.entryPrice);
      var tp = pick.levels ? firstNum(pick.levels.target) : null;
      var sp = pick.levels ? firstNum(pick.levels.stop) : null;
      if (ep) out.push({ kind: "entry", price: ep, label: "편입가 " + fmtPrice(ep, s), color: COL.entry });
      if (tp) out.push({ kind: "target", price: tp, label: "목표 " + fmtPrice(tp, s) + (String(pick.levels.target || "").indexOf("~") >= 0 ? " (1차)" : ""), color: COL.target });
      if (sp) out.push({ kind: "stop", price: sp, label: "손절 " + fmtPrice(sp, s), color: COL.stop });
    } else {
      out.push({ kind: "resistance", price: an.resistance20, label: "저항 " + fmtPrice(an.resistance20, s) + " (20봉 고가)", color: COL.res });
      out.push({ kind: "support", price: an.support20, label: "지지 " + fmtPrice(an.support20, s) + " (20봉 저가)", color: COL.sup });
    }
    return out;
  }

  function refStorageKey(key) { return "chart_ref_lines_" + key; }

  function getCustomRefs(key) {
    var arr = null;
    var raw = lsGet(refStorageKey(key));
    if (raw) { try { arr = JSON.parse(raw); } catch (e) { arr = null; } }
    if (!arr && memRefs[key]) arr = memRefs[key];
    if (!arr || !(arr instanceof Array)) arr = [];
    return arr;
  }

  function setCustomRefs(key, arr) {
    memRefs[key] = arr;
    lsSet(refStorageKey(key), JSON.stringify(arr));
  }

  /* ======================================================
   * 자동 차트 분석
   * ====================================================== */
  function sigOut(sg, d) {
    if (!sg) return null;
    return { i: sg.i, type: sg.type, date: d.t[sg.i], score: sg.score, text: sg.text };
  }

  function buildAnalysis(key, tf) {
    var s = SYMS[key];
    if (!s) return null;
    tf = tf || "day";
    var d = s[tfKey(tf)];
    if (!d || !d.t || d.t.length < 2) return null;
    var n = d.t.length, i = n - 1;
    var comp = getComputed(key, tf);
    var close = d.c[i], prev = d.c[i - 1];
    var chgPct = prev ? (close / prev - 1) * 100 : 0;
    var ma5 = lastVal(comp.ma5), ma20 = lastVal(comp.ma20), ma60 = lastVal(comp.ma60), ma120 = lastVal(comp.ma120);
    var e12 = comp.bot.e12[i], e26 = comp.bot.e26[i];
    var alignment = "데이터 부족";
    if (ma5 !== null && ma20 !== null && ma60 !== null) {
      if (ma5 > ma20 && ma20 > ma60) alignment = "정배열";
      else if (ma5 < ma20 && ma20 < ma60) alignment = "역배열";
      else alignment = "혼조";
    }
    var trend = "데이터 부족", trendTone = "flat";
    if (ma20 !== null && ma60 !== null) {
      if (close > ma20 && ma20 >= ma60 && e12 > e26) { trend = "강세"; trendTone = "up"; }
      else if (close < ma20 && ma20 <= ma60 && e12 < e26) { trend = "약세"; trendTone = "down"; }
      else if (close > ma20 && e12 > e26) { trend = "강세(단기 반등)"; trendTone = "up"; }
      else if (close < ma20 && e12 < e26) { trend = "약세(단기 조정)"; trendTone = "down"; }
      else { trend = "중립"; trendTone = "flat"; }
    }
    var disp20 = ma20 ? (close / ma20 - 1) * 100 : null;
    var disp60 = ma60 ? (close / ma60 - 1) * 100 : null;
    var r = comp.rsi[i];
    var rsiState = r === null || r === undefined ? "계산 불가" : (r >= 70 ? "과매수" : (r <= 30 ? "과매도" : (r >= 55 ? "매수 우위" : (r <= 45 ? "매도 우위" : "중립"))));
    var lv20 = levelsOf(d, 20), lv60 = levelsOf(d, 60);
    var bs = comp.bot.score[i];
    var botState = bs >= 70 ? "매수추세 · 과열" : (bs <= 30 ? "침체" : (bs >= 60 ? "매수추세" : (bs < 40 ? "약세 전환 주의" : "중립")));
    var det = comp.bot.detail[i];
    var sigs = comp.bot.signals, lastBuy = null, lastSell = null, buyCount = 0, sellCount = 0;
    for (var k = 0; k < sigs.length; k++) {
      if (sigs[k].type === "BUY") { lastBuy = sigs[k]; buyCount++; } else { lastSell = sigs[k]; sellCount++; }
    }
    function retBack(back) {
      var j = i - back;
      return j >= 0 && d.c[j] ? (close / d.c[j] - 1) * 100 : null;
    }
    var vSum = 0, vc = 0;
    for (k = Math.max(0, i - 19); k <= i; k++) { if (d.v && d.v[k] > 0) { vSum += d.v[k]; vc++; } }
    var vAvg20 = vc ? vSum / vc : null;
    var volRatio = (vAvg20 && d.v && d.v[i] > 0) ? d.v[i] / vAvg20 : null;
    var pick = findPick(s);
    return {
      key: key, sym: s.sym, name: s.name, tf: tf, tfLabel: TF_LABEL[tf],
      date: d.t[i], dateText: fmtDateFull(d.t[i]),
      close: close, prevClose: prev, chgPct: chgPct,
      ma5: ma5, ma20: ma20, ma60: ma60, ma120: ma120, ema12: e12, ema26: e26,
      alignment: alignment, trend: trend, trendTone: trendTone,
      disp20: disp20, disp60: disp60,
      rsi: r === null || r === undefined ? null : r, rsiState: rsiState,
      support20: lv20.low, resistance20: lv20.high, support60: lv60.low, resistance60: lv60.high,
      distSupport: lv20.low ? (close / lv20.low - 1) * 100 : null,
      distResistance: lv20.high ? (close / lv20.high - 1) * 100 : null,
      botScore: bs, botState: botState,
      botDetail: { trend: det.trendScore, momentum: det.momScore, breakout: det.breakScore, pos: det.pos * 100, volRatio: det.volRatio },
      lastBuy: sigOut(lastBuy, d), lastSell: sigOut(lastSell, d), buyCount: buyCount, sellCount: sellCount,
      ret5: retBack(5), ret20: retBack(20), ret60: retBack(60),
      volLast: d.v ? d.v[i] : 0, vAvg20: vAvg20, volRatio: volRatio,
      bars: n, firstDate: d.t[0], firstDateText: fmtDateFull(d.t[0]),
      isPick: !!pick, pickName: pick ? pick.name : null
    };
  }

  function matchesFilter(id) {
    var q = String(state.pickerFilter || "").replace(/^\s+|\s+$/g, "").toLowerCase();
    if (!q) return true;
    var s = SYMS[id];
    var hay = [id, s.sym, s.name, s.code, s.ticker, s.yahoo, s.group, GROUP_LABEL[s.group] || ""].join(" ").toLowerCase();
    return hay.indexOf(q) >= 0;
  }

  /* ======================================================
   * 뷰 상태 조작
   * ====================================================== */
  function curData() { return SYMS[state.key] ? SYMS[state.key][tfKey(state.tf)] : null; }

  function resetView() {
    var d = curData();
    if (!d) return;
    var n = d.t.length;
    var want = TF_DEF[state.tf] || 60;
    state.count = clamp(want, Math.min(TF_MIN, n), n);
    state.start = Math.max(0, n - state.count);
  }

  function setStart(v) {
    var d = curData();
    if (!d) return;
    var n = d.t.length;
    var s2 = clamp(v, 0, Math.max(0, n - state.count));
    if (s2 === state.start) return;
    state.start = s2;
    state.hover = -1;
    renderLegend();
    updateTip();
    redrawCharts();
  }

  function setCount(newCount, anchorStart) {
    var d = curData();
    if (!d) return;
    var n = d.t.length;
    var c = clamp(Math.round(newCount), Math.min(TF_MIN, n), n);
    state.count = c;
    state.start = clamp(anchorStart === undefined ? state.start : anchorStart, 0, Math.max(0, n - c));
    state.hover = -1;
    renderControls();
    renderLegend();
    updateTip();
    redrawCharts();
  }

  function zoomBy(f) {
    if (!state.open) return;
    setCount(Math.round(state.count * f), state.start + Math.round((state.count - Math.round(state.count * f)) / 2));
  }

  function resetZoom() {
    if (!state.open) return;
    resetView();
    state.hover = -1;
    renderControls();
    renderLegend();
    updateTip();
    redrawCharts();
  }

  function setTimeframe(tf) {
    if (!TF_LABEL[tf]) return false;
    if (state.tf === tf && state.open) { return true; }
    state.tf = tf;
    state.hover = -1;
    resetView();
    renderAll();
    saveSetting("chart_tf", tf);
    return true;
  }

  function toggleLog() {
    state.log = !state.log;
    saveSetting("chart_log", state.log ? "1" : "0");
    renderHeader();
    renderControls();
    redrawCharts();
    return state.log;
  }

  function toggleRef() {
    state.refOn = !state.refOn;
    saveSetting("chart_ref", state.refOn ? "1" : "0");
    renderControls();
    renderRefChips();
    redrawCharts();
    return state.refOn;
  }

  function toggleIndicator(id) {
    if (!IND_BY[id]) return false;
    state.ind[id] = !state.ind[id];
    saveSetting("chart_ind_" + id, state.ind[id] ? "1" : "0");
    renderChips();
    renderSubpanels();
    renderAnalysis();
    renderLegend();
    redrawCharts();
    return state.ind[id];
  }

  function addCompare(key) {
    if (!SYMS[key] || key === state.key) return false;
    if (state.compare.indexOf(key) >= 0) return false;
    if (state.compare.length >= 6) return false;
    state.compare.push(key);
    rebuildCompareSelect();
    renderCompareChips();
    renderAnalysis();
    redrawCharts();
    return true;
  }

  function removeCompare(key) {
    var idx = state.compare.indexOf(key);
    if (idx < 0) return false;
    state.compare.splice(idx, 1);
    rebuildCompareSelect();
    renderCompareChips();
    renderAnalysis();
    redrawCharts();
    return true;
  }

  function addRefLine(price, memo) {
    if (!state.key) return false;
    var p = typeof price === "number" ? price : parseFloat(String(price === null || price === undefined ? "" : price).replace(/,/g, ""));
    if (!p || !(p > 0) || !isFinite(p)) return false;
    var arr = getCustomRefs(state.key).slice();
    arr.push({ id: "r" + (refSeq++), p: p, m: String(memo === null || memo === undefined ? "" : memo).replace(/^\s+|\s+$/g, "").slice(0, 30) });
    setCustomRefs(state.key, arr);
    renderRefChips();
    redrawCharts();
    return true;
  }

  function removeRefLine(id) {
    if (!state.key) return false;
    var arr = getCustomRefs(state.key), out = [];
    for (var i = 0; i < arr.length; i++) if (String(arr[i].id) !== String(id)) out.push(arr[i]);
    setCustomRefs(state.key, out);
    renderRefChips();
    redrawCharts();
    return true;
  }

  function saveSetting(k, v) { lsSet(k, v); }

  function loadSettings() {
    var tf = lsGet("chart_tf");
    if (tf && TF_LABEL[tf]) state.tf = tf;
    var lg = lsGet("chart_log");
    if (lg !== null) state.log = lg !== "0";
    var rf = lsGet("chart_ref");
    if (rf !== null) state.refOn = rf !== "0";
    for (var i = 0; i < IND_META.length; i++) {
      var id = IND_META[i].id;
      var v = lsGet("chart_ind_" + id);
      if (v !== null) state.ind[id] = v === "1";
    }
  }

  function enabledSubs() {
    var out = [];
    for (var i = 0; i < SUB_ORDER.length; i++) if (state.ind[SUB_ORDER[i]]) out.push(SUB_ORDER[i]);
    return out;
  }
  function enabledOverlays() {
    var out = [];
    for (var i = 0; i < OVER_ORDER.length; i++) if (state.ind[OVER_ORDER[i]]) out.push(OVER_ORDER[i]);
    return out;
  }

  /* ======================================================
   * DOM 렌더: 헤더 · 컨트롤 · 범례 · 칩 · 서브패널 · 분석
   * ====================================================== */
  function renderHeader() {
    var s = SYMS[state.key], d = curData();
    if (!s || !d) return;
    var title = $("chart-title");
    if (title) {
      clear(title);
      title.appendChild(document.createTextNode(s.name));
      title.appendChild(el("span", "chart-title-sym", s.sym + (s.code && s.group === "kr" ? " · " + s.code : "")));
    }
    var sub = $("chart-sub");
    if (sub) {
      sub.textContent = TF_LABEL[state.tf] + " " + d.t.length + "봉 (" + fmtDateFull(d.t[0]) + " ~ " + fmtDateFull(d.t[d.t.length - 1]) + ") · " +
        (state.log ? "로그" : "선형") + " 스케일 · " + GROUP_LABEL[s.group] + " · " + (s.ticker || s.sym) + " · " + PROVIDER_LABEL[s.provider || ""] + " " + (CD.updatedAt || "");
    }
    var foot = $("chart-foot");
    if (foot) {
      foot.textContent = "데이터: " + (CD.source || "공개 시세") + " · " + TF_LABEL[state.tf] + " 실제 OHLCV (일 260봉 / 주 150봉 / 월 120봉 보관) · 기준 " + (CD.updatedAt || "-") +
        " · 봉차트·BOT 지표·자동 분석은 참고용 계산이며 투자 권유가 아닙니다.";
    }
  }

  function renderControls() {
    var tfBox = $("chart-tf");
    if (tfBox) {
      var btns = tfBox.children || [];
      for (var i = 0; i < btns.length; i++) {
        var b = btns[i], on = b.dataset && b.dataset.tf === state.tf;
        b.className = "chart-seg-btn" + (on ? " is-on" : "");
        b.setAttribute("aria-pressed", on ? "true" : "false");
      }
    }
    var logBtn = $("chart-log");
    if (logBtn) {
      logBtn.className = "chart-toggle" + (state.log ? " is-on" : "");
      logBtn.setAttribute("aria-pressed", state.log ? "true" : "false");
      logBtn.textContent = "로그";
    }
    var refBtn = $("chart-ref");
    if (refBtn) {
      refBtn.className = "chart-toggle" + (state.refOn ? " is-on" : "");
      refBtn.setAttribute("aria-pressed", state.refOn ? "true" : "false");
      refBtn.textContent = "기준선";
    }
    var d = curData();
    var n = d ? d.t.length : 0;
    var zin = $("chart-zoom-in"), zout = $("chart-zoom-out");
    if (zin) zin.disabled = state.count <= Math.min(TF_MIN, n);
    if (zout) zout.disabled = state.count >= n;
  }

  function renderLegend() {
    var host = $("chart-legend");
    var s = SYMS[state.key], d = curData();
    if (!host || !s || !d) return;
    var n = d.t.length;
    var end = Math.min(state.start + state.count, n);
    var i = state.hover >= state.start && state.hover < end ? state.hover : end - 1;
    var prev = i > 0 ? d.c[i - 1] : d.c[i];
    var chg = prev ? (d.c[i] / prev - 1) * 100 : 0;
    var tone = chg > 0 ? "up" : (chg < 0 ? "down" : "flat");
    var comp = getComputed(state.key, state.tf);
    clear(host);
    host.appendChild(el("span", "lg-date", fmtDateFull(d.t[i])));
    var defs = [["시", fmtPrice(d.o[i], s)], ["고", fmtPrice(d.h[i], s)], ["저", fmtPrice(d.l[i], s)], ["종", fmtPrice(d.c[i], s)]];
    defs.forEach(function (kv) {
      var sp = el("span", "lg-ohlc");
      sp.appendChild(el("b", "", kv[0]));
      sp.appendChild(document.createTextNode(" " + kv[1]));
      host.appendChild(sp);
    });
    host.appendChild(el("span", "lg-chg " + tone, (chg > 0 ? "▲ +" : (chg < 0 ? "▼ " : "")) + chg.toFixed(2) + "%"));
    host.appendChild(el("span", "lg-item", "거래량 " + fmtNum(d.v ? d.v[i] : 0, 0)));
    host.appendChild(el("span", "lg-item", "BOT " + comp.bot.score[i].toFixed(1)));
    if (state.ind.rsi && comp.rsi[i] !== null && comp.rsi[i] !== undefined) host.appendChild(el("span", "lg-item", "RSI " + comp.rsi[i].toFixed(1)));
    if (state.ind.ma) {
      [["MA5", comp.ma5, COL.ma5], ["MA20", comp.ma20, COL.ma20], ["MA60", comp.ma60, COL.ma60], ["MA120", comp.ma120, COL.ma120]].forEach(function (m) {
        if (m[1][i] !== null && m[1][i] !== undefined) {
          var sp = el("span", "lg-ind", m[0] + " " + fmtPrice(m[1][i], s));
          sp.style.color = m[2];
          host.appendChild(sp);
        }
      });
    }
    if (state.ind.bb && comp.bb.mid[i] !== null) {
      var bsp = el("span", "lg-ind", "BB 상 " + fmtPrice(comp.bb.up[i], s) + " / 하 " + fmtPrice(comp.bb.low[i], s));
      bsp.style.color = COL.bb;
      host.appendChild(bsp);
    }
  }

  function renderChips() {
    var host = $("chart-indicators");
    if (!host) return;
    clear(host);
    for (var i = 0; i < IND_META.length; i++) {
      var m = IND_META[i];
      var on = !!state.ind[m.id];
      var chip = el("button", "ind-chip" + (on ? " is-on" : ""));
      chip.type = "button";
      chip.dataset.ind = m.id;
      chip.setAttribute("aria-pressed", on ? "true" : "false");
      var dot = el("i", "ind-dot");
      dot.style.color = m.color;
      chip.appendChild(dot);
      chip.appendChild(document.createTextNode(m.label));
      (function (id) {
        chip.addEventListener("click", function () { toggleIndicator(id); });
      })(m.id);
      host.appendChild(chip);
    }
  }

  function renderRefChips() {
    var host = $("chart-ref-chips");
    if (!host || !state.key) return;
    clear(host);
    var s = SYMS[state.key];
    var an = buildAnalysis(state.key, state.tf);
    if (state.refOn && an) {
      var autos = autoRefLines(state.key, state.tf, an);
      autos.forEach(function (r) {
        var chip = el("span", "ref-chip is-auto", r.label);
        chip.style.borderLeftColor = r.color;
        host.appendChild(chip);
      });
    } else {
      host.appendChild(el("span", "ref-chip is-off", "자동 기준선 꺼짐 — 상단 ‘기준선’ 버튼으로 켜기"));
    }
    var customs = getCustomRefs(state.key);
    for (var i = 0; i < customs.length; i++) {
      var c = customs[i];
      var chip = el("span", "ref-chip is-custom", "내 기준선 " + fmtPrice(c.p, s) + (c.m ? " · " + c.m : ""));
      chip.dataset.ref = String(c.id);
      var x = el("button", "ref-x", "×");
      x.type = "button";
      x.dataset.refRemove = String(c.id);
      x.setAttribute("aria-label", "내 기준선 " + fmtPrice(c.p, s) + " 삭제");
      (function (id) {
        x.addEventListener("click", function (ev) {
          if (ev && ev.stopPropagation) ev.stopPropagation();
          removeRefLine(id);
        });
      })(c.id);
      chip.appendChild(x);
      host.appendChild(chip);
    }
    if (!host.firstChild) host.appendChild(el("span", "ref-chip is-off", "저장된 기준선 없음 — 가격과 메모를 넣고 + 기준선"));
  }

  function renderCompareChips() {
    var host = $("chart-compare-chips");
    if (!host) return;
    clear(host);
    var d = curData();
    var n = d ? d.t.length : 0;
    var end = Math.min(state.start + state.count, n);
    for (var i = 0; i < state.compare.length; i++) {
      var ck = state.compare[i];
      var cs = SYMS[ck];
      if (!cs) continue;
      var color = CMP_COLORS[i % CMP_COLORS.length];
      var ret = compareReturnOver(ck, state.tf, d, state.start, end);
      var chip = el("span", "cmp-chip");
      chip.dataset.cmp = ck;
      chip.style.borderLeftColor = color;
      var dot = el("i", "cmp-dot");
      dot.style.background = color;
      chip.appendChild(dot);
      chip.appendChild(document.createTextNode(" " + cs.sym + " " + (ret === null ? "–" : fmtSigned(ret, 2, "%"))));
      var x = el("button", "ref-x", "×");
      x.type = "button";
      x.dataset.remove = ck;
      x.setAttribute("aria-label", cs.sym + " 비교 삭제");
      (function (id) {
        x.addEventListener("click", function (ev) {
          if (ev && ev.stopPropagation) ev.stopPropagation();
          removeCompare(id);
        });
      })(ck);
      chip.appendChild(x);
      host.appendChild(chip);
    }
    if (!state.compare.length) host.appendChild(el("span", "ref-chip is-off", "비교 티커 없음 — 위에서 다른 티커를 선택하면 수익률(%)로 겹쳐 표시"));
  }

  function subHeadText(id, an, comp) {
    var i = comp.bot.score.length - 1;
    if (id === "vol") {
      return fmtNum(an.volLast || 0, 0) + (an.volRatio ? " · 20봉 평균 대비 " + an.volRatio.toFixed(2) + "배" : " · 거래량 없음");
    }
    if (id === "bot") {
      return "BOT " + an.botScore.toFixed(1) + " · " + an.botState + " · ▲BUY 60↑ / ▼SELL 40↓";
    }
    if (id === "rsi") {
      return "RSI " + (an.rsi === null ? "–" : an.rsi.toFixed(1)) + " · " + an.rsiState;
    }
    if (id === "macd") {
      var m = comp.macd.macd[i], sg = comp.macd.signal[i], h = comp.macd.hist[i];
      return "MACD " + fmtFlex(m) + " · Signal " + fmtFlex(sg) + " · Hist " + fmtSigned(h, Math.abs(h) >= 100 ? 1 : 2);
    }
    return "";
  }

  function renderSubpanels() {
    var host = $("chart-subpanels");
    if (!host) return;
    clear(host);
    var an = buildAnalysis(state.key, state.tf);
    var comp = getComputed(state.key, state.tf);
    if (!an) return;
    var subs = enabledSubs();
    for (var i = 0; i < subs.length; i++) {
      var id = subs[i];
      var meta = IND_BY[id];
      var sec = el("section", "chart-sub");
      sec.dataset.sub = id;
      var head = el("div", "chart-sub-head");
      var nm = el("span", "chart-sub-name", meta.label);
      nm.style.color = meta.color;
      head.appendChild(nm);
      head.appendChild(el("span", "chart-sub-val", subHeadText(id, an, comp)));
      var cv = el("canvas", "chart-canvas chart-sub-canvas");
      cv.dataset.subCanvas = id;
      cv.setAttribute("aria-label", meta.label + " 보조지표 패널");
      sec.appendChild(head);
      sec.appendChild(cv);
      host.appendChild(sec);
    }
  }

  function anItem(grid, title, mainText, mainTone, subs) {
    var it = el("section", "an-item");
    it.appendChild(el("h4", "", title));
    it.appendChild(el("p", "an-main" + (mainTone ? " " + mainTone : ""), mainText));
    (subs || []).forEach(function (t, idx) {
      if (t === null || t === undefined || t === "") return;
      it.appendChild(el("p", "an-sub" + (idx > 0 ? " dim" : ""), t));
    });
    grid.appendChild(it);
    return it;
  }

  function renderAnalysis() {
    var host = $("chart-analysis");
    var s = SYMS[state.key], d = curData();
    if (!host || !s || !d) return;
    var an = buildAnalysis(state.key, state.tf);
    var comp = getComputed(state.key, state.tf);
    if (!an) return;
    clear(host);
    var head = el("div", "an-head");
    head.appendChild(el("h3", "", "자동 차트 분석"));
    head.appendChild(el("span", "an-stamp", s.name + " · " + TF_LABEL[state.tf] + " · " + an.dateText + " 종가 기준"));
    host.appendChild(head);
    var grid = el("div", "an-grid");

    anItem(grid, "추세 판정", an.trend + " · " + an.alignment, an.trendTone, [
      "MA5 " + fmtPrice(an.ma5, s) + " / MA20 " + fmtPrice(an.ma20, s) + " / MA60 " + fmtPrice(an.ma60, s) + (an.ma120 !== null ? " / MA120 " + fmtPrice(an.ma120, s) : ""),
      "EMA12 " + fmtPrice(an.ema12, s) + (an.ema12 >= an.ema26 ? " > " : " < ") + "EMA26 " + fmtPrice(an.ema26, s) + " · 종가 " + fmtPrice(an.close, s) + " (" + fmtSigned(an.chgPct, 2, "%") + ")"
    ]);
    anItem(grid, "20일·60일선 이격도", "20일 " + fmtSigned(an.disp20, 2, "%") + " · 60일 " + fmtSigned(an.disp60, 2, "%"), an.disp20 === null ? "flat" : (an.disp20 >= 0 ? "up" : "down"), [
      an.disp20 === null ? "20일선 계산에 봉이 부족합니다" : "종가가 20일선 " + (an.disp20 >= 0 ? "위" : "아래") + " (+" + Math.abs(an.disp20).toFixed(2) + "% 이격)",
      an.disp60 === null ? "60일선 계산에 봉이 부족합니다" : "종가가 60일선 " + (an.disp60 >= 0 ? "위" : "아래") + " · 60일선 " + fmtPrice(an.ma60, s)
    ]);
    anItem(grid, "RSI (14)", (an.rsi === null ? "–" : an.rsi.toFixed(1)) + " · " + an.rsiState, an.rsi === null ? "flat" : (an.rsi >= 70 ? "up" : (an.rsi <= 30 ? "down" : "flat")), [
      "70 이상 과매수 · 30 이하 과매도 · 현재 " + an.rsiState
    ]);
    anItem(grid, "지지선 · 저항선", "지지 " + fmtPrice(an.support20, s) + " · 저항 " + fmtPrice(an.resistance20, s), "flat", [
      "20봉 최저~최고 기준 · 현재가 대비 지지 " + fmtSigned(an.distSupport, 2, "%") + " · 저항 " + fmtSigned(an.distResistance, 2, "%"),
      "60봉 지지 " + fmtPrice(an.support60, s) + " · 60봉 저항 " + fmtPrice(an.resistance60, s)
    ]);
    anItem(grid, "BOT 지표", an.botScore.toFixed(1) + " · " + an.botState, an.botScore >= 60 ? "up" : (an.botScore < 40 ? "down" : "flat"), [
      "추세 " + an.botDetail.trend.toFixed(0) + " · 모멘텀 " + an.botDetail.momentum.toFixed(0) + " · 돌파 " + an.botDetail.breakout.toFixed(0) + " (20봉 고가권 " + Math.round(an.botDetail.pos) + "% · 거래량 " + an.botDetail.volRatio.toFixed(2) + "배)",
      "계산식: 0.40×추세(EMA12/26) + 0.30×모멘텀(RSI14) + 0.30×돌파(20봉 고저 위치·거래량 배수) → 0~100점 · 70↑ 매수추세·과열, 30↓ 침체"
    ]);
    var buyLine = an.lastBuy ? "▲ BUY " + fmtDateFull(an.lastBuy.date) + " · BOT " + an.lastBuy.score.toFixed(1) : "기간 내 BUY 시그널 없음";
    var sellLine = an.lastSell ? "▼ SELL " + fmtDateFull(an.lastSell.date) + " · BOT " + an.lastSell.score.toFixed(1) : "기간 내 SELL 시그널 없음";
    anItem(grid, "최근 BOT 시그널", an.lastBuy ? ("▲ BUY " + fmtDateFull(an.lastBuy.date)) : (an.lastSell ? ("▼ SELL " + fmtDateFull(an.lastSell.date)) : "최근 시그널 없음"), an.lastBuy ? "up" : (an.lastSell ? "down" : "flat"), [
      buyLine + (an.lastBuy ? " — " + an.lastBuy.text : ""),
      sellLine + (an.lastSell ? " — " + an.lastSell.text : ""),
      "전체 기간 BUY " + an.buyCount + "회 · SELL " + an.sellCount + "회 (60 상향 돌파 ▲BUY / 40 하향 이탈 ▼SELL)"
    ]);
    anItem(grid, "기간 수익률 · 거래량", "5봉 " + fmtSigned(an.ret5, 2, "%") + " · 20봉 " + fmtSigned(an.ret20, 2, "%") + " · 60봉 " + fmtSigned(an.ret60, 2, "%"), an.ret20 === null ? "flat" : (an.ret20 >= 0 ? "up" : "down"), [
      "최근 거래량 " + fmtNum(an.volLast || 0, 0) + (an.vAvg20 ? " · 20봉 평균 " + fmtNum(an.vAvg20, 0) : "") + (an.volRatio ? " · 배수 " + an.volRatio.toFixed(2) + "배" : "")
    ]);

    if (state.compare.length) {
      var n = d.t.length, end = Math.min(state.start + state.count, n);
      var baseRet = d.c[end - 1] && d.c[state.start] ? (d.c[end - 1] / d.c[state.start] - 1) * 100 : null;
      var cmpBox = el("section", "an-item an-compare");
      cmpBox.appendChild(el("h4", "", "비교 티커 수익률 (표시 구간)"));
      cmpBox.appendChild(el("p", "an-main", s.sym + " " + fmtSigned(baseRet, 2, "%")));
      var cmpSubs = [];
      for (var ci = 0; ci < state.compare.length; ci++) {
        var ck = state.compare[ci], cs = SYMS[ck];
        if (!cs) continue;
        var cr = compareReturnOver(ck, state.tf, d, state.start, end);
        cmpSubs.push(cs.sym + " " + fmtSigned(cr, 2, "%") + " — " + s.sym + " 대비 " + fmtSigned(cr !== null && baseRet !== null ? cr - baseRet : null, 2, "%p"));
      }
      cmpSubs.forEach(function (t, idx) { cmpBox.appendChild(el("p", "an-sub" + (idx > 0 ? " dim" : ""), t)); });
      grid.appendChild(cmpBox);
    }
    host.appendChild(grid);

    var logic = el("p", "chart-foot", "종가 기준 자동 계산입니다. 봉 방향·지표는 추세 참고용이며 매수·매도 권유가 아닙니다.");
    host.appendChild(logic);
  }

  /* ======================================================
   * 비교 티커 수익률
   * ====================================================== */
  function compareSeriesMap(cmpKey, tf, d, start, end) {
    var cs = SYMS[cmpKey];
    if (!cs) return null;
    var cd = cs[tfKey(tf)];
    if (!cd || !cd.t || !cd.t.length) return null;
    var t0 = d.t[start];
    var j0 = 0;
    while (j0 < cd.t.length && cd.t[j0] < t0) j0++;
    if (j0 >= cd.t.length) return null;
    var base0 = cd.c[j0];
    if (!base0) return null;
    var map = {};
    var p = j0;
    for (var i = start; i < end; i++) {
      while (p + 1 < cd.t.length && cd.t[p + 1] <= d.t[i]) p++;
      if (cd.t[p] <= d.t[i]) map[i] = cd.c[p] / base0 - 1;
    }
    return { map: map, base0: base0, baseIndex: j0 };
  }

  function compareReturnOver(cmpKey, tf, d, start, end) {
    if (!d) return null;
    var ser = compareSeriesMap(cmpKey, tf, d, start, end);
    if (!ser) return null;
    var last = null;
    for (var i = start; i < end; i++) if (ser.map[i] !== undefined) last = ser.map[i];
    return last === null ? null : last * 100;
  }

  /* ======================================================
   * 캔버스 드로잉
   * ====================================================== */
  function measureW() {
    var wrap = $("chart-main-wrap");
    var w = 0;
    if (wrap) {
      w = wrap.clientWidth || 0;
      if (!w && wrap.getBoundingClientRect) w = wrap.getBoundingClientRect().width || 0;
    }
    if (!w) w = Math.min(360, (window.innerWidth || 360) - 24);
    return Math.max(120, Math.round(w));
  }

  function mainH() { return (window.innerWidth || 390) >= 760 ? 420 : 320; }
  function subH(id) { return id === "vol" ? 62 : (id === "bot" ? 92 : (id === "rsi" ? 84 : 86)); }

  function prepCanvas(cv, cssW, cssH) {
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    cv.width = Math.max(1, Math.round(cssW * dpr));
    cv.height = Math.max(1, Math.round(cssH * dpr));
    if (cv.style) { cv.style.width = cssW + "px"; cv.style.height = cssH + "px"; }
    var ctx = cv.getContext ? cv.getContext("2d") : null;
    if (ctx) {
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.clearRect(0, 0, cssW, cssH);
    }
    return ctx;
  }

  function geomMain(cssW, cssH) {
    return { x: 6, y: 12, w: Math.max(20, cssW - 6 - 56), h: Math.max(20, cssH - 12 - 22) };
  }
  function geomSub(cssW, cssH) {
    return { x: 6, y: 6, w: Math.max(20, cssW - 6 - 56), h: Math.max(12, cssH - 6 - 16) };
  }

  function niceTicks(lo, hi, count) {
    if (!(hi > lo)) return [lo];
    var span = hi - lo;
    var step = Math.pow(10, Math.floor(Math.log(span / count) / Math.LN10));
    var err = span / count / step;
    if (err >= 7.5) step *= 10; else if (err >= 3.5) step *= 5; else if (err >= 1.5) step *= 2;
    var ticks = [], v = Math.ceil(lo / step) * step;
    for (var k = 0; k < 60 && v <= hi + step * 1e-6; k++) {
      ticks.push(Math.round(v / step) * step);
      v += step;
    }
    return ticks;
  }

  function dash(ctx, arr) { if (ctx.setLineDash) ctx.setLineDash(arr || []); }

  function drawMain() {
    var cv = $("chart-main");
    var s = SYMS[state.key];
    var d = curData();
    if (!cv || !s || !d) return;
    var n = d.t.length;
    var end = Math.min(state.start + state.count, n);
    var start = Math.max(0, end - state.count);
    state.start = start;
    var cssW = measureW(), cssH = mainH();
    var ctx = prepCanvas(cv, cssW, cssH);
    if (!ctx) return;
    var G = geomMain(cssW, cssH);
    var comp = getComputed(state.key, state.tf);
    var an = buildAnalysis(state.key, state.tf);
    var i, j, v;

    // --- 가격 범위 ---
    var lo = Infinity, hi = -Infinity;
    for (i = start; i < end; i++) {
      if (d.l[i] < lo) lo = d.l[i];
      if (d.h[i] > hi) hi = d.h[i];
    }
    if (!(hi > lo)) { lo = lo * 0.99; hi = hi * 1.01; }
    function include(arr) {
      for (var q = start; q < end; q++) {
        var val = arr[q];
        if (val !== null && val !== undefined && isFinite(val)) {
          if (val < lo) lo = val;
          if (val > hi) hi = val;
        }
      }
    }
    if (state.ind.ma) { include(comp.ma5); include(comp.ma20); include(comp.ma60); include(comp.ma120); }
    if (state.ind.bb) { include(comp.bb.up); include(comp.bb.low); }
    var cmpMaps = [];
    for (i = 0; i < state.compare.length; i++) {
      var ck = state.compare[i];
      var ser = compareSeriesMap(ck, state.tf, d, start, end);
      if (!ser) continue;
      var color = CMP_COLORS[i % CMP_COLORS.length];
      var base0 = d.c[start];
      var syn = {};
      var mn = Infinity, mx = -Infinity;
      for (j = start; j < end; j++) {
        if (ser.map[j] !== undefined) {
          var sp = base0 * (1 + ser.map[j]);
          syn[j] = sp;
          if (sp < mn) mn = sp;
          if (sp > mx) mx = sp;
        }
      }
      if (mn < Infinity) {
        // 비교선이 캔들 범위를 지나치게 벗어나면 스케일이 망가질 수 있어 1.8배 이내만 반영
        if (mn > lo / 1.8 && mx < hi * 1.8) { if (mn < lo) lo = mn; if (mx > hi) hi = mx; }
        cmpMaps.push({ key: ck, sym: SYMS[ck].sym, color: color, syn: syn });
      }
    }

    // --- 자동·커스텀 기준선 ---
    var autos = state.refOn && an ? autoRefLines(state.key, state.tf, an) : [];
    var customs = getCustomRefs(state.key);
    var range0 = hi - lo || hi * 0.01 || 1;
    var nearLo = lo - range0 * 0.25, nearHi = hi + range0 * 0.25;
    var refDraw = [];
    for (i = 0; i < autos.length; i++) {
      var ar = autos[i];
      if (ar.price > 0 && ar.price >= nearLo && ar.price <= nearHi) {
        refDraw.push(ar);
        if (ar.price < lo) lo = ar.price;
        if (ar.price > hi) hi = ar.price;
      }
    }
    for (i = 0; i < customs.length; i++) {
      var cr = customs[i];
      if (cr.p > 0 && cr.p >= nearLo && cr.p <= nearHi) {
        refDraw.push({ kind: "custom", price: cr.p, label: "내 기준선 " + fmtPrice(cr.p, s) + (cr.m ? " · " + cr.m : ""), color: COL.custom });
        if (cr.p < lo) lo = cr.p;
        if (cr.p > hi) hi = cr.p;
      }
    }

    var pad = (hi - lo) * 0.06 || hi * 0.02 || 1;
    lo -= pad; hi += pad;
    var useLog = !!state.log && lo > 0;
    var loT = useLog ? Math.log(lo) : lo;
    var hiT = useLog ? Math.log(hi) : hi;
    function Y(p) {
      if (useLog) return G.y + (hiT - Math.log(Math.max(p, 1e-9))) / (hiT - loT) * G.h;
      return G.y + (hiT - p) / (hiT - loT) * G.h;
    }
    var count = end - start;
    var bw = G.w / count;
    function X(idx) { return G.x + (idx - start + 0.5) * bw; }

    // 배경
    ctx.fillStyle = "#0A1120";
    ctx.fillRect(0, 0, cssW, cssH);

    // 가로 그리드 + 우측 가격축
    ctx.lineWidth = 1;
    ctx.font = "10.5px " + MONO;
    ctx.textBaseline = "middle";
    ctx.textAlign = "left";
    var ticks = niceTicks(lo, hi, 5);
    for (i = 0; i < ticks.length; i++) {
      v = ticks[i];
      var gy = Math.round(Y(v)) + 0.5;
      if (gy < G.y - 1 || gy > G.y + G.h + 1) continue;
      ctx.strokeStyle = COL.grid;
      ctx.beginPath(); ctx.moveTo(G.x, gy); ctx.lineTo(G.x + G.w, gy); ctx.stroke();
      ctx.fillStyle = COL.axis;
      ctx.fillText(fmtPrice(v, s), G.x + G.w + 5, gy);
    }
    // 세로 그리드 + 날짜축
    var stepX = Math.max(1, Math.ceil(count / 5));
    ctx.textAlign = "center";
    ctx.textBaseline = "alphabetic";
    for (i = start + Math.floor(stepX / 2); i < end; i += stepX) {
      var gx = Math.round(X(i)) + 0.5;
      ctx.strokeStyle = COL.grid;
      ctx.beginPath(); ctx.moveTo(gx, G.y); ctx.lineTo(gx, G.y + G.h); ctx.stroke();
      ctx.fillStyle = COL.axis;
      ctx.fillText(fmtDateAxis(d.t[i], state.tf), gx, cssH - 6);
    }

    // 볼린저밴드 밴드 영역
    if (state.ind.bb) {
      ctx.beginPath();
      var started = false;
      for (i = start; i < end; i++) {
        if (comp.bb.up[i] === null) continue;
        if (!started) { ctx.moveTo(X(i), Y(comp.bb.up[i])); started = true; } else ctx.lineTo(X(i), Y(comp.bb.up[i]));
      }
      for (i = end - 1; i >= start; i--) {
        if (comp.bb.low[i] === null) continue;
        ctx.lineTo(X(i), Y(comp.bb.low[i]));
      }
      ctx.closePath();
      ctx.fillStyle = "rgba(167,139,250,0.07)";
      ctx.fill();
    }

    // 캔들·오버레이·비교선은 플롯 영역 안으로 클리핑
    if (ctx.save) { ctx.save(); }
    if (ctx.beginPath) { ctx.beginPath(); ctx.rect(G.x, G.y - 2, G.w, G.h + 4); ctx.clip(); }

    // 캔들
    var bodyW = Math.max(1, Math.min(bw * 0.66, 16));
    for (i = start; i < end; i++) {
      var up = d.c[i] >= d.o[i];
      var col = up ? COL.up : COL.down;
      var x = X(i), yO = Y(d.o[i]), yC = Y(d.c[i]), yH = Y(d.h[i]), yL = Y(d.l[i]);
      ctx.strokeStyle = col;
      ctx.fillStyle = col;
      ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(x, yH); ctx.lineTo(x, yL); ctx.stroke();
      var top = Math.min(yO, yC), bh = Math.max(1, Math.abs(yC - yO));
      ctx.fillRect(x - bodyW / 2, top, bodyW, bh);
    }

    // 라인 헬퍼
    function polyline(arr, color, width, dashArr) {
      ctx.strokeStyle = color;
      ctx.lineWidth = width || 1.3;
      dash(ctx, dashArr || []);
      ctx.beginPath();
      var st = false;
      for (var q = start; q < end; q++) {
        var val = arr[q];
        if (val === null || val === undefined || !isFinite(val)) { st = false; continue; }
        var px = X(q), py = Y(val);
        if (!st) { ctx.moveTo(px, py); st = true; } else ctx.lineTo(px, py);
      }
      ctx.stroke();
      dash(ctx, []);
    }
    function hline(price, color, label, dashArr, width) {
      if (!(price > 0) || price < lo || price > hi) return;
      var y = Math.round(Y(price)) + 0.5;
      ctx.strokeStyle = color;
      ctx.lineWidth = width || 1.2;
      dash(ctx, dashArr || [5, 4]);
      ctx.beginPath(); ctx.moveTo(G.x, y); ctx.lineTo(G.x + G.w, y); ctx.stroke();
      dash(ctx, []);
      if (!label) return;
      ctx.font = "10px " + MONO;
      ctx.textAlign = "left";
      ctx.textBaseline = "bottom";
      var tw = ctx.measureText ? ctx.measureText(label).width : label.length * 6;
      var ly = clamp(y - 3, G.y + 13, G.y + G.h - 2);
      var lx = G.x + 4;
      ctx.fillStyle = "rgba(7,13,27,0.84)";
      ctx.fillRect(lx - 2, ly - 12, tw + 7, 13);
      ctx.fillStyle = color;
      ctx.fillText(label, lx + 1, ly);
    }

    // MA 오버레이
    if (state.ind.ma) {
      polyline(comp.ma120, COL.ma120, 1.2);
      polyline(comp.ma60, COL.ma60, 1.3);
      polyline(comp.ma20, COL.ma20, 1.4);
      polyline(comp.ma5, COL.ma5, 1.1);
    }
    // 볼린저밴드 선
    if (state.ind.bb) {
      polyline(comp.bb.up, "rgba(167,139,250,0.9)", 1.1, [4, 3]);
      polyline(comp.bb.mid, "rgba(148,163,184,0.9)", 1.1);
      polyline(comp.bb.low, "rgba(167,139,250,0.9)", 1.1, [4, 3]);
    }
    // 지지·저항선 오버레이 (마지막 봉 기준 20봉·60봉 고저)
    if (state.ind.sr && an) {
      if (an.resistance20) hline(an.resistance20, COL.res, "저항(20봉) " + fmtPrice(an.resistance20, s), [6, 4]);
      if (an.support20) hline(an.support20, COL.sup, "지지(20봉) " + fmtPrice(an.support20, s), [6, 4]);
      if (an.resistance60) hline(an.resistance60, "rgba(255,107,122,0.65)", "저항(60봉) " + fmtPrice(an.resistance60, s), [2, 4], 1);
      if (an.support60) hline(an.support60, "rgba(74,222,128,0.65)", "지지(60봉) " + fmtPrice(an.support60, s), [2, 4], 1);
    }
    // 자동·커스텀 기준선
    for (i = 0; i < refDraw.length; i++) {
      var rr = refDraw[i];
      hline(rr.price, rr.color, rr.label, rr.kind === "price" ? [2, 3] : [7, 4], rr.kind === "price" ? 1.3 : 1.5);
    }
    // 비교 티커 (수익률 정규화 오버레이)
    for (i = 0; i < cmpMaps.length; i++) {
      var cm = cmpMaps[i];
      ctx.strokeStyle = cm.color;
      ctx.lineWidth = 1.7;
      dash(ctx, []);
      ctx.beginPath();
      var st2 = false;
      for (j = start; j < end; j++) {
        if (cm.syn[j] === undefined) { st2 = false; continue; }
        var cx = X(j), cy = Y(cm.syn[j]);
        if (!st2) { ctx.moveTo(cx, cy); st2 = true; } else ctx.lineTo(cx, cy);
      }
      ctx.stroke();
    }

    // BOT 시그널 마커 (▲ BUY / ▼ SELL)
    var sigs = comp.bot.signals;
    for (i = 0; i < sigs.length; i++) {
      var sg = sigs[i];
      if (sg.i < start || sg.i >= end) continue;
      var sx = X(sg.i);
      var isBuy = sg.type === "BUY";
      var sy = isBuy ? Y(d.l[sg.i]) + 6 : Y(d.h[sg.i]) - 6;
      ctx.fillStyle = isBuy ? "#4ADE80" : "#FF6B7A";
      ctx.beginPath();
      if (isBuy) { ctx.moveTo(sx, sy); ctx.lineTo(sx - 4.5, sy + 7); ctx.lineTo(sx + 4.5, sy + 7); }
      else { ctx.moveTo(sx, sy); ctx.lineTo(sx - 4.5, sy - 7); ctx.lineTo(sx + 4.5, sy - 7); }
      ctx.closePath();
      ctx.fill();
      if (bw >= 4.2) {
        ctx.font = "8.5px " + MONO;
        ctx.textAlign = "center";
        ctx.textBaseline = isBuy ? "top" : "bottom";
        ctx.fillText(isBuy ? "BUY" : "SELL", sx, isBuy ? sy + 8 : sy - 8);
      }
    }

    if (ctx.restore) { ctx.restore(); }

    // 크로스헤어
    if (state.hover >= start && state.hover < end) {
      var hx = Math.round(X(state.hover)) + 0.5;
      var hy = Math.round(Y(d.c[state.hover])) + 0.5;
      ctx.strokeStyle = "rgba(226,232,240,0.5)";
      ctx.lineWidth = 1;
      dash(ctx, [3, 3]);
      ctx.beginPath(); ctx.moveTo(hx, G.y); ctx.lineTo(hx, G.y + G.h); ctx.stroke();
      ctx.beginPath(); ctx.moveTo(G.x, hy); ctx.lineTo(G.x + G.w, hy); ctx.stroke();
      dash(ctx, []);
      ctx.fillStyle = COL.accent;
      ctx.beginPath(); ctx.arc(hx, hy, 3, 0, Math.PI * 2); ctx.fill();
      // 하단 날짜 태그
      var dl = fmtDateFull(d.t[state.hover]);
      ctx.font = "10px " + MONO;
      ctx.textAlign = "center";
      ctx.textBaseline = "alphabetic";
      var dw = ctx.measureText ? ctx.measureText(dl).width : dl.length * 6;
      ctx.fillStyle = "rgba(7,13,27,0.92)";
      ctx.fillRect(clamp(hx - dw / 2 - 4, 0, cssW - dw - 8), cssH - 16, dw + 8, 14);
      ctx.fillStyle = COL.bright;
      ctx.fillText(dl, clamp(hx, dw / 2 + 4, cssW - dw / 2 - 4), cssH - 5);
    }

    // 좌상단 모드 뱃지
    ctx.font = "9.5px " + MONO;
    ctx.textAlign = "left";
    ctx.textBaseline = "top";
    ctx.fillStyle = "rgba(148,163,184,0.85)";
    ctx.fillText((useLog ? "LOG" : "LINEAR") + " · " + TF_LABEL[state.tf] + " · " + start + "~" + (end - 1) + "/" + n, G.x + 3, G.y + 2);
  }

  function findSubCanvas(id) {
    var host = $("chart-subpanels");
    if (!host) return null;
    var kids = host.children || [];
    for (var i = 0; i < kids.length; i++) {
      if (kids[i].dataset && kids[i].dataset.sub === id) {
        var ck = kids[i].children || [];
        for (var j = 0; j < ck.length; j++) if (ck[j].tagName === "CANVAS") return ck[j];
      }
    }
    return null;
  }

  function drawSub(id, cv, d) {
    var cssW = measureW(), cssH = subH(id);
    var ctx = prepCanvas(cv, cssW, cssH);
    if (!ctx) return;
    var G = geomSub(cssW, cssH);
    var n = d.t.length;
    var end = Math.min(state.start + state.count, n);
    var start = Math.max(0, end - state.count);
    var count = end - start;
    var bw = G.w / count;
    function X(idx) { return G.x + (idx - start + 0.5) * bw; }
    var comp = getComputed(state.key, state.tf), i;
    ctx.fillStyle = "#0A1120";
    ctx.fillRect(0, 0, cssW, cssH);
    ctx.font = "10px " + MONO;

    if (id === "vol") {
      var maxV = 0;
      for (i = start; i < end; i++) if (d.v[i] > maxV) maxV = d.v[i];
      if (!maxV) {
        ctx.fillStyle = COL.quiet; ctx.textAlign = "center"; ctx.textBaseline = "middle";
        ctx.fillText("거래량 데이터 없음 (지수·환율)", cssW / 2, cssH / 2);
        return;
      }
      var barW = Math.max(1, Math.min(bw * 0.62, 14));
      ctx.strokeStyle = COL.grid; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(G.x, G.y + G.h + 0.5); ctx.lineTo(G.x + G.w, G.y + G.h + 0.5); ctx.stroke();
      for (i = start; i < end; i++) {
        var up = d.c[i] >= d.o[i];
        ctx.fillStyle = up ? "rgba(240,69,90,0.78)" : "rgba(59,130,246,0.78)";
        var h = Math.max(1, d.v[i] / maxV * G.h);
        ctx.fillRect(X(i) - barW / 2, G.y + G.h - h, barW, h);
      }
      ctx.fillStyle = COL.axis; ctx.textAlign = "left"; ctx.textBaseline = "middle";
      ctx.fillText(compactNum(maxV), G.x + G.w + 5, G.y + 8);
    } else if (id === "bot") {
      function BY(v2) { return G.y + (100 - v2) / 100 * G.h; }
      // 과열·침체 밴드
      ctx.fillStyle = "rgba(240,69,90,0.10)"; ctx.fillRect(G.x, G.y, G.w, BY(70) - G.y);
      ctx.fillStyle = "rgba(59,130,246,0.13)"; ctx.fillRect(G.x, BY(30), G.w, G.y + G.h - BY(30));
      // 기준선 70/30
      ctx.lineWidth = 1;
      dash(ctx, [5, 4]);
      ctx.strokeStyle = "rgba(255,107,122,0.75)";
      ctx.beginPath(); ctx.moveTo(G.x, BY(70) + 0.5); ctx.lineTo(G.x + G.w, BY(70) + 0.5); ctx.stroke();
      ctx.strokeStyle = "rgba(96,165,250,0.8)";
      ctx.beginPath(); ctx.moveTo(G.x, BY(30) + 0.5); ctx.lineTo(G.x + G.w, BY(30) + 0.5); ctx.stroke();
      // 60/40 시그널 기준 (점선)
      ctx.strokeStyle = "rgba(148,163,184,0.35)";
      dash(ctx, [2, 4]);
      ctx.beginPath(); ctx.moveTo(G.x, BY(60) + 0.5); ctx.lineTo(G.x + G.w, BY(60) + 0.5); ctx.stroke();
      ctx.beginPath(); ctx.moveTo(G.x, BY(40) + 0.5); ctx.lineTo(G.x + G.w, BY(40) + 0.5); ctx.stroke();
      dash(ctx, []);
      ctx.fillStyle = "rgba(255,107,122,0.9)"; ctx.textAlign = "left"; ctx.textBaseline = "middle";
      ctx.fillText("70 과열", G.x + G.w + 5, BY(70));
      ctx.fillStyle = "rgba(96,165,250,0.95)";
      ctx.fillText("30 침체", G.x + G.w + 5, BY(30));
      // BOT 점수 라인
      ctx.strokeStyle = COL.accent; ctx.lineWidth = 1.6;
      ctx.beginPath();
      var st = false;
      for (i = start; i < end; i++) {
        var sv = comp.bot.score[i];
        if (sv === undefined) { st = false; continue; }
        var px = X(i), py = BY(clamp(sv, 0, 100));
        if (!st) { ctx.moveTo(px, py); st = true; } else ctx.lineTo(px, py);
      }
      ctx.stroke();
      // 시그널 점
      for (i = 0; i < comp.bot.signals.length; i++) {
        var sg = comp.bot.signals[i];
        if (sg.i < start || sg.i >= end) continue;
        ctx.fillStyle = sg.type === "BUY" ? "#4ADE80" : "#FF6B7A";
        ctx.beginPath();
        ctx.arc(X(sg.i), BY(clamp(sg.score, 0, 100)), 3, 0, Math.PI * 2);
        ctx.fill();
      }
      // 현재 점수 말풍선
      var lastI = end - 1;
      ctx.fillStyle = COL.bright;
      ctx.fillRect(X(lastI) - 16, clamp(BY(comp.bot.score[lastI]) - 8, G.y, G.y + G.h - 14), 32, 13);
      ctx.fillStyle = "#0A1120";
      ctx.textAlign = "center"; ctx.textBaseline = "middle";
      ctx.fillText(comp.bot.score[lastI].toFixed(0), X(lastI), BY(comp.bot.score[lastI]) - 1);
    } else if (id === "rsi") {
      function RY(v2) { return G.y + (100 - v2) / 100 * G.h; }
      ctx.lineWidth = 1;
      dash(ctx, [5, 4]);
      ctx.strokeStyle = "rgba(255,107,122,0.75)";
      ctx.beginPath(); ctx.moveTo(G.x, RY(70) + 0.5); ctx.lineTo(G.x + G.w, RY(70) + 0.5); ctx.stroke();
      ctx.strokeStyle = "rgba(96,165,250,0.8)";
      ctx.beginPath(); ctx.moveTo(G.x, RY(30) + 0.5); ctx.lineTo(G.x + G.w, RY(30) + 0.5); ctx.stroke();
      dash(ctx, []);
      ctx.fillStyle = "rgba(255,107,122,0.9)"; ctx.textAlign = "left"; ctx.textBaseline = "middle";
      ctx.fillText("70", G.x + G.w + 5, RY(70));
      ctx.fillStyle = "rgba(96,165,250,0.95)";
      ctx.fillText("30", G.x + G.w + 5, RY(30));
      ctx.strokeStyle = COL.ma5; ctx.lineWidth = 1.6;
      ctx.beginPath();
      var st2 = false;
      for (i = start; i < end; i++) {
        var rv = comp.rsi[i];
        if (rv === null || rv === undefined) { st2 = false; continue; }
        var px2 = X(i), py2 = RY(clamp(rv, 0, 100));
        if (!st2) { ctx.moveTo(px2, py2); st2 = true; } else ctx.lineTo(px2, py2);
      }
      ctx.stroke();
    } else if (id === "macd") {
      var mMax = 0;
      for (i = start; i < end; i++) {
        mMax = Math.max(mMax, Math.abs(comp.macd.macd[i]), Math.abs(comp.macd.signal[i]), Math.abs(comp.macd.hist[i]));
      }
      if (!mMax) mMax = 1;
      mMax *= 1.15;
      function MY(v2) { return G.y + (mMax - v2) / (2 * mMax) * G.h; }
      ctx.strokeStyle = COL.grid; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(G.x, Math.round(MY(0)) + 0.5); ctx.lineTo(G.x + G.w, Math.round(MY(0)) + 0.5); ctx.stroke();
      var hw = Math.max(1, Math.min(bw * 0.55, 10));
      for (i = start; i < end; i++) {
        var hv = comp.macd.hist[i];
        ctx.fillStyle = hv >= 0 ? "rgba(240,69,90,0.8)" : "rgba(59,130,246,0.8)";
        var y0 = MY(0), y1 = MY(hv);
        ctx.fillRect(X(i) - hw / 2, Math.min(y0, y1), hw, Math.max(1, Math.abs(y1 - y0)));
      }
      ctx.strokeStyle = COL.accent; ctx.lineWidth = 1.4;
      ctx.beginPath();
      var stm = false;
      for (i = start; i < end; i++) {
        var mv = comp.macd.macd[i];
        if (!stm) { ctx.moveTo(X(i), MY(mv)); stm = true; } else ctx.lineTo(X(i), MY(mv));
      }
      ctx.stroke();
      ctx.strokeStyle = COL.ma5; ctx.lineWidth = 1.3;
      ctx.beginPath();
      var sts = false;
      for (i = start; i < end; i++) {
        var gv = comp.macd.signal[i];
        if (!sts) { ctx.moveTo(X(i), MY(gv)); sts = true; } else ctx.lineTo(X(i), MY(gv));
      }
      ctx.stroke();
      ctx.fillStyle = COL.axis; ctx.textAlign = "left"; ctx.textBaseline = "middle";
      ctx.fillText(compactNum(mMax), G.x + G.w + 5, G.y + 8);
    }

    // 크로스헤어 세로선 (서브패널 공통)
    if (state.hover >= start && state.hover < end) {
      var hx2 = Math.round(X(state.hover)) + 0.5;
      ctx.strokeStyle = "rgba(226,232,240,0.35)";
      ctx.lineWidth = 1;
      dash(ctx, [3, 3]);
      ctx.beginPath(); ctx.moveTo(hx2, G.y); ctx.lineTo(hx2, G.y + G.h); ctx.stroke();
      dash(ctx, []);
    }
  }

  function redrawCharts() {
    if (!state.open || !state.key) return;
    var d = curData();
    if (!d) return;
    drawMain();
    var subs = enabledSubs();
    for (var i = 0; i < subs.length; i++) {
      var cv = findSubCanvas(subs[i]);
      if (cv) drawSub(subs[i], cv, d);
    }
  }

  /* ======================================================
   * 툴팁
   * ====================================================== */
  function updateTip() {
    var tip = $("chart-tip");
    if (!tip) return;
    var s = SYMS[state.key], d = curData();
    var n = d ? d.t.length : 0;
    var end = Math.min(state.start + state.count, n);
    if (!d || state.hover < state.start || state.hover >= end) {
      tip.setAttribute("hidden", "");
      state.lastTip = "";
      return;
    }
    var i = state.hover;
    var prev = i > 0 ? d.c[i - 1] : d.c[i];
    var chg = prev ? (d.c[i] / prev - 1) * 100 : 0;
    var tone = chg > 0 ? "up" : (chg < 0 ? "down" : "flat");
    var comp = getComputed(state.key, state.tf);
    clear(tip);
    var lines = [];
    var dateEl = el("div", "tip-date", fmtDateFull(d.t[i]) + " · " + TF_LABEL[state.tf]);
    tip.appendChild(dateEl);
    lines.push(fmtDateFull(d.t[i]));
    function row(label, val, cls) {
      var r = el("div", "tip-row");
      r.appendChild(el("span", "", label));
      var b = el("b", cls || "", val);
      r.appendChild(b);
      tip.appendChild(r);
      lines.push(label + " " + val);
    }
    row("시", fmtPrice(d.o[i], s));
    row("고", fmtPrice(d.h[i], s));
    row("저", fmtPrice(d.l[i], s));
    row("종", fmtPrice(d.c[i], s));
    row("등락", (chg > 0 ? "▲ +" : (chg < 0 ? "▼ " : "")) + chg.toFixed(2) + "%", tone);
    row("거래량", fmtNum(d.v ? d.v[i] : 0, 0));
    row("BOT", comp.bot.score[i].toFixed(1));
    if (comp.rsi[i] !== null && comp.rsi[i] !== undefined) row("RSI", comp.rsi[i].toFixed(1));
    for (var c = 0; c < state.compare.length; c++) {
      var ck = state.compare[c], cs = SYMS[ck];
      var ser = compareSeriesMap(ck, state.tf, d, state.start, end);
      if (!ser || !cs) continue;
      var rv = ser.map[i];
      row(cs.sym, rv === undefined ? "–" : fmtSigned(rv * 100, 2, "%"));
    }
    tip.removeAttribute("hidden");
    state.lastTip = lines.join(" | ");
    var cssW = measureW();
    var bw2 = (cssW - 62) / Math.max(1, state.count);
    var px = 6 + (i - state.start + 0.5) * bw2;
    tip.style.left = clamp(px + 14, 6, Math.max(6, cssW - 200)) + "px";
    tip.style.top = "8px";
  }

  function hoverBar(i) {
    var d = curData();
    if (!d) return;
    var n = d.t.length;
    var end = Math.min(state.start + state.count, n);
    var ni = (i === null || i === undefined || i < state.start || i >= end) ? -1 : i;
    if (ni === state.hover) return;
    state.hover = ni;
    renderLegend();
    updateTip();
    redrawCharts();
  }

  /* ======================================================
   * 셀렉터(종목 선택·검색 / 비교 티커)
   * ====================================================== */
  function rebuildPicker() {
    var sel = $("chart-picker");
    if (!sel) return;
    clear(sel);
    for (var g = 0; g < GROUP_ORDER.length; g++) {
      var grp = GROUP_ORDER[g];
      var ids = symbolIds(grp);
      var og = document.createElement("optgroup");
      og.setAttribute("label", GROUP_LABEL[grp]);
      var added = 0;
      for (var i = 0; i < ids.length; i++) {
        var id = ids[i];
        if (!matchesFilter(id)) continue;
        var s = SYMS[id];
        var o = document.createElement("option");
        o.value = id;
        o.textContent = (s.group === "kr" && s.code ? s.name + " (" + s.code + ")" : s.sym + " · " + s.name);
        og.appendChild(o);
        added++;
      }
      if (added) sel.appendChild(og);
    }
    sel.value = state.key || "";
    if (typeof state.pickerFilter === "string" && state.pickerFilter) {
      // 검색 중에는 선택값을 비워 둔다 (브라우저가 자동으로 첫 옵션을 고르지 않게)
      var has = false;
      if (state.key && matchesFilter(state.key)) has = true;
      sel.value = has ? state.key : "";
    }
  }

  function rebuildCompareSelect() {
    var sel = $("chart-compare-add");
    if (!sel) return;
    clear(sel);
    var ph = document.createElement("option");
    ph.value = "";
    ph.textContent = "＋ 비교 티커 추가 — 다른 티커 선택";
    sel.appendChild(ph);
    for (var g = 0; g < GROUP_ORDER.length; g++) {
      var grp = GROUP_ORDER[g];
      var ids = symbolIds(grp);
      var og = document.createElement("optgroup");
      og.setAttribute("label", GROUP_LABEL[grp]);
      var added = 0;
      for (var i = 0; i < ids.length; i++) {
        var id = ids[i];
        if (id === state.key || state.compare.indexOf(id) >= 0) continue;
        var s = SYMS[id];
        var o = document.createElement("option");
        o.value = id;
        o.textContent = (s.group === "kr" && s.code ? s.name + " (" + s.code + ")" : s.sym + " · " + s.name);
        og.appendChild(o);
        added++;
      }
      if (added) sel.appendChild(og);
    }
    sel.value = "";
  }

  /* ======================================================
   * 열기 / 닫기 / 전체 렌더
   * ====================================================== */
  function renderAll() {
    if (!state.key || !SYMS[state.key]) return;
    var d = curData();
    if (!d) return;
    var n = d.t.length;
    state.count = clamp(state.count, Math.min(TF_MIN, n), n);
    state.start = clamp(state.start, 0, Math.max(0, n - state.count));
    renderHeader();
    renderWatchToggle();
    renderControls();
    renderChips();
    renderLegend();
    renderRefChips();
    renderCompareChips();
    renderSubpanels();
    renderAnalysis();
    redrawCharts();
    updateTip();
  }

  function openSymbol(key) {
    if (!SYMS[key]) return false;
    var modal = $("chart-modal");
    if (!modal) return false;
    state.key = key;
    state.open = true;
    state.hover = -1;
    state.compare = [];
    state.pickerFilter = "";
    var search = $("chart-search");
    if (search) search.value = "";
    if (!seriesOf(key, state.tf)) {
      if (seriesOf(key, "day")) state.tf = "day";
    }
    resetView();
    modal.removeAttribute("hidden");
    if (document.body && document.body.style) document.body.style.overflow = "hidden";
    rebuildPicker();
    rebuildCompareSelect();
    renderAll();
    var closeBtn = $("chart-close");
    if (closeBtn && closeBtn.focus) { try { closeBtn.focus(); } catch (e) { /* ignore */ } }
    return true;
  }

  function closeChart() {
    var modal = $("chart-modal");
    if (modal) modal.setAttribute("hidden", "");
    state.open = false;
    state.hover = -1;
    drag = null; pointers = {}; pinch = null;
    if (document.body && document.body.style) document.body.style.overflow = "";
    return true;
  }

  function snapshot() {
    var an = state.key ? buildAnalysis(state.key, state.tf) : null;
    var custom = state.key ? getCustomRefs(state.key) : [];
    var autos = (state.key && an) ? autoRefLines(state.key, state.tf, an) : [];
    var d = state.key ? curData() : null;
    return {
      available: true,
      open: state.open,
      key: state.key,
      sym: state.key && SYMS[state.key] ? SYMS[state.key].sym : "",
      name: state.key && SYMS[state.key] ? SYMS[state.key].name : "",
      group: state.key && SYMS[state.key] ? SYMS[state.key].group : "",
      tf: state.tf,
      log: state.log,
      refOn: state.refOn,
      ind: { ma: !!state.ind.ma, bb: !!state.ind.bb, sr: !!state.ind.sr, vol: !!state.ind.vol, bot: !!state.ind.bot, rsi: !!state.ind.rsi, macd: !!state.ind.macd },
      compare: state.compare.slice(),
      start: state.start,
      count: state.count,
      bars: d ? d.t.length : 0,
      visible: d ? Math.min(state.count, d.t.length) : 0,
      hover: state.hover,
      lastTip: state.lastTip,
      autoRefs: autos.map(function (r) { return r.label; }),
      customRefs: custom.map(function (c) { return { id: c.id, p: c.p, m: c.m }; }),
      subpanels: enabledSubs(),
      overlays: enabledOverlays(),
      watch: state.key ? watchHas(state.key) : false,
      analysis: an
    };
  }

  /* ======================================================
   * 이벤트 바인딩
   * ====================================================== */
  function plotBarW() {
    var d = curData();
    if (!d) return 6;
    var cssW = measureW();
    var count = Math.min(state.count, d.t.length);
    return (cssW - 62) / Math.max(1, count);
  }

  function evX(ev) {
    var cv = $("chart-main");
    if (!cv) return 0;
    var rect = cv.getBoundingClientRect ? cv.getBoundingClientRect() : { left: 0, width: 360 };
    return (ev.clientX || 0) - (rect.left || 0);
  }
  function evY(ev) {
    var cv = $("chart-main");
    if (!cv) return 0;
    var rect = cv.getBoundingClientRect ? cv.getBoundingClientRect() : { top: 0, height: 320 };
    return (ev.clientY || 0) - (rect.top || 0);
  }
  function pointerCount() { return Object.keys(pointers).length; }
  function pinchDist() {
    var ids = Object.keys(pointers);
    if (ids.length < 2) return 0;
    var a = pointers[ids[0]], b = pointers[ids[1]];
    var dx = a.x - b.x, dy = a.y - b.y;
    return Math.sqrt(dx * dx + dy * dy);
  }

  function bindEvents() {
    var modal = $("chart-modal");
    if (modal && modal.addEventListener) {
      modal.addEventListener("keydown", function (ev) {
        if (ev && (ev.key === "Escape" || ev.keyCode === 27)) closeChart();
      });
    }
    var closeBtn = $("chart-close");
    if (closeBtn) closeBtn.addEventListener("click", function () { closeChart(); });
    var watchBtn = $("chart-watch");
    if (watchBtn) watchBtn.addEventListener("click", function () { if (state.key) watchToggle(state.key); });

    var logBtn = $("chart-log");
    if (logBtn) logBtn.addEventListener("click", function () { toggleLog(); });
    var refBtn = $("chart-ref");
    if (refBtn) refBtn.addEventListener("click", function () { toggleRef(); });
    var zi = $("chart-zoom-in");
    if (zi) zi.addEventListener("click", function () { zoomBy(0.75); });
    var zo = $("chart-zoom-out");
    if (zo) zo.addEventListener("click", function () { zoomBy(1.33); });
    var zr = $("chart-zoom-reset");
    if (zr) zr.addEventListener("click", function () { resetZoom(); });

    var picker = $("chart-picker");
    if (picker) picker.addEventListener("change", function () {
      var v = picker.value;
      if (v && SYMS[v]) openSymbol(v);
    });
    var search = $("chart-search");
    if (search) search.addEventListener("input", function () {
      state.pickerFilter = search.value || "";
      rebuildPicker();
    });
    if (search) search.addEventListener("keydown", function (ev) {
      if (ev && (ev.key === "Enter" || ev.keyCode === 13)) {
        var ids = symbolIds(), hit = null;
        for (var i = 0; i < ids.length; i++) { if (matchesFilter(ids[i])) { hit = ids[i]; break; } }
        if (hit) openSymbol(hit);
      }
    });
    var cmpSel = $("chart-compare-add");
    if (cmpSel) cmpSel.addEventListener("change", function () {
      var v = cmpSel.value;
      if (v && SYMS[v]) addCompare(v);
    });

    var refAdd = $("chart-ref-add");
    if (refAdd) refAdd.addEventListener("click", onRefAddClick);
    var refPrice = $("chart-ref-price");
    if (refPrice) refPrice.addEventListener("keydown", function (ev) {
      if (ev && (ev.key === "Enter" || ev.keyCode === 13)) onRefAddClick();
    });
    var refMemo = $("chart-ref-memo");
    if (refMemo) refMemo.addEventListener("keydown", function (ev) {
      if (ev && (ev.key === "Enter" || ev.keyCode === 13)) onRefAddClick();
    });

    var cv = $("chart-main");
    if (cv && cv.addEventListener) {
      cv.addEventListener("pointerdown", function (ev) {
        if (!state.open) return;
        var pid = ev.pointerId === undefined ? 0 : ev.pointerId;
        pointers[pid] = { x: ev.clientX || 0, y: ev.clientY || 0 };
        if (pointerCount() === 2) {
          pinch = { d: pinchDist(), count: state.count, start: state.start };
          drag = null;
          return;
        }
        drag = { x: ev.clientX || 0, start: state.start, moved: false };
        if (cv.setPointerCapture && ev.pointerId !== undefined) { try { cv.setPointerCapture(ev.pointerId); } catch (e) { /* ignore */ } }
      });
      cv.addEventListener("pointermove", function (ev) {
        if (!state.open) return;
        var pid = ev.pointerId === undefined ? 0 : ev.pointerId;
        if (pointers[pid]) { pointers[pid].x = ev.clientX || 0; pointers[pid].y = ev.clientY || 0; }
        if (pointerCount() === 2 && pinch) {
          var dd = pinchDist();
          if (pinch.d > 0 && dd > 0) {
            var f = pinch.d / dd;
            setCount(Math.round(pinch.count * f), pinch.start + Math.round((pinch.count - Math.round(pinch.count * f)) / 2));
          }
          return;
        }
        if (drag) {
          var dx = (ev.clientX || 0) - drag.x;
          if (Math.abs(dx) > 4) drag.moved = true;
          if (drag.moved) {
            var shift = Math.round(-dx / Math.max(1, plotBarW()));
            setStart(drag.start + shift);
          }
          return;
        }
        var d = curData();
        if (!d) return;
        var x = evX(ev), y = evY(ev);
        var idx = state.start + Math.floor((x - 6) / Math.max(1, plotBarW()));
        if (y < 0 || y > mainH() || idx < state.start || idx >= Math.min(state.start + state.count, d.t.length)) hoverBar(-1);
        else hoverBar(idx);
      });
      var endDrag = function (ev) {
        var pid = ev && ev.pointerId !== undefined ? ev.pointerId : 0;
        delete pointers[pid];
        if (pointerCount() < 2) pinch = null;
        if (drag && !drag.moved) {
          var d = curData();
          if (d) {
            var x = evX(ev);
            var idx = state.start + Math.floor((x - 6) / Math.max(1, plotBarW()));
            if (idx >= state.start && idx < Math.min(state.start + state.count, d.t.length)) hoverBar(idx);
          }
        }
        drag = null;
      };
      cv.addEventListener("pointerup", endDrag);
      cv.addEventListener("pointercancel", endDrag);
      cv.addEventListener("pointerleave", function (ev) {
        if (drag) return;
        var pid = ev && ev.pointerId !== undefined ? ev.pointerId : 0;
        delete pointers[pid];
        hoverBar(-1);
      });
      cv.addEventListener("wheel", function (ev) {
        if (!state.open) return;
        if (ev && ev.preventDefault) ev.preventDefault();
        var dlt = ev && ev.deltaY ? ev.deltaY : 0;
        if (dlt) zoomBy(dlt > 0 ? 1.15 : 0.87);
      }, false);
    }

    if (window.addEventListener) {
      window.addEventListener("resize", function () {
        if (state.open) redrawCharts();
      });
    }
  }

  function onRefAddClick() {
    var priceEl = $("chart-ref-price"), memoEl = $("chart-ref-memo"), errEl = $("chart-ref-err");
    var raw = priceEl ? priceEl.value : "";
    var p = parseFloat(String(raw || "").replace(/,/g, ""));
    if (!p || !(p > 0) || !isFinite(p)) {
      if (errEl) errEl.textContent = "가격을 숫자로 입력하세요 (예: 5200 또는 0.8228).";
      return;
    }
    var ok = addRefLine(p, memoEl ? memoEl.value : "");
    if (!ok) {
      if (errEl) errEl.textContent = "기준선을 추가하지 못했습니다.";
      return;
    }
    if (errEl) errEl.textContent = "";
    if (priceEl) priceEl.value = "";
    if (memoEl) memoEl.value = "";
  }

  function buildTfButtons() {
    var tfBox = $("chart-tf");
    if (!tfBox) return;
    clear(tfBox);
    var ids = ["day", "week", "month"], labels = ["일", "주", "월"];
    for (var i = 0; i < ids.length; i++) {
      var b = el("button", "chart-seg-btn" + (ids[i] === state.tf ? " is-on" : ""), labels[i]);
      b.type = "button";
      b.dataset.tf = ids[i];
      b.setAttribute("aria-pressed", ids[i] === state.tf ? "true" : "false");
      (function (btn) {
        btn.addEventListener("click", function () { setTimeframe(btn.dataset.tf); });
      })(b);
      tfBox.appendChild(b);
    }
  }

  /* ======================================================
   * 초기화 & 공개 API
   * ====================================================== */
  loadSettings();
  buildTfButtons();
  bindEvents();

  window.MARKET_CHART_VIEWER = {
    available: true,
    open: openSymbol,
    close: closeChart,
    isOpen: function () { return state.open; },
    getState: snapshot,
    setTimeframe: setTimeframe,
    toggleLog: toggleLog,
    toggleRef: toggleRef,
    toggleIndicator: toggleIndicator,
    addCompare: addCompare,
    removeCompare: removeCompare,
    addRefLine: addRefLine,
    removeRefLine: removeRefLine,
    toggleWatch: function (key) { return watchToggle(key || state.key); },
    watchlist: function () { return readWatchlist(); },
    zoom: function (factor) { setCount(Math.round(state.count * factor), state.start); return state.count; },
    pan: function (bars) { setStart(state.start + bars); return state.start; },
    hoverBar: hoverBar,
    clearHover: function () { hoverBar(-1); },
    analyse: function (key, tf) { return buildAnalysis(key || state.key, tf || state.tf); },
    symbols: function () { return symbolIds(); },
    __test: { sma: sma, ema: emaArr, rsi: rsiArr, bot: function (key, tf) { return getComputed(key, tf).bot.score; } }
  };
})();
