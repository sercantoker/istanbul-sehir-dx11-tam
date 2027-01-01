import { chromium } from 'playwright';
import fs from 'fs';
import path from 'path';
import crypto from 'crypto';
import { Readable } from 'stream';
import { pipeline } from 'stream/promises';

const TARGET_URL = 'https://istanbulsimulator.com/sehir/';
const TARGET_ORIGIN = new URL(TARGET_URL).origin;
const SCOPE_PATH = '/sehir';

const EXTRA_URLS = [
  'https://cdn.tailwindcss.com/?plugins=forms,container-queries',
  'https://istanbulsimulator.com/sehir/veri/kisi.gz',
  'https://istanbulsimulator.com/veri/kisi.gz'
];

const ALLOWED_ORIGINS = new Set([
  TARGET_ORIGIN,
  'https://www.istanbulsimulator.com',
  'https://cdn.jsdelivr.net',
  'https://unpkg.com',
  'https://cdnjs.cloudflare.com',
  'https://fonts.googleapis.com',
  'https://fonts.gstatic.com',
  'https://cdn.tailwindcss.com'
]);

const EXCLUDED_HOSTS = new Set([
  'static.cloudflareinsights.com',
  'www.google-analytics.com',
  'analytics.google.com',
  'www.googletagmanager.com',
  'connect.facebook.net'
]);

const IGNORE_TOKENS = new Set([
  'true', 'false', 'null', 'undefined', 'none', 'auto', 'block', 'flex', 'grid',
  'inline', 'hidden', 'visible', 'relative', 'absolute', 'fixed', 'static',
  'center', 'left', 'right', 'top', 'bottom', 'solid', 'normal', 'bold', 'italic',
  'default', 'pointer', 'window', 'document', 'canvas', 'webgl', 'webgl2', '2d',
  'div', 'span', 'button', 'input', 'img', 'audio', 'video', 'script', 'link',
  'style', 'head', 'body', 'html', 'click', 'keydown', 'keyup', 'mousedown',
  'mouseup', 'mousemove', 'wheel', 'resize', 'load', 'error', 'change', 'submit',
  'get', 'post', 'put', 'delete', 'utf-8', 'utf8', 'json', 'text', 'blob',
  'arraybuffer', 'cors', 'no-cors', 'same-origin', 'omit', 'include', 'function',
  'object', 'string', 'number', 'boolean', 'return', 'const', 'let', 'var',
  'import', 'export', 'from', 'async', 'await', 'rgba', 'rgb', 'hsl', 'transparent'
]);

const MAX_PAGES = 6;
const MAX_SCAN_TOTAL_MS = 8 * 60 * 1000;
const MAX_PAGE_WAIT_MS = 180 * 1000;
const IDLE_AFTER_LOAD_MS = 20000;
const MAX_DISCOVERED_FETCHES = 12000;
const MAX_DISCOVERY_MS = 18 * 60 * 1000;
const MAX_DISCOVERY_PASSES = 8;
const MAX_SCAN_BYTES = 10 * 1024 * 1024;
const CONCURRENCY = 12;
const PROBE_CONCURRENCY = 16;
const FETCH_TIMEOUT_MS = 60000;
const BODY_TIMEOUT_MS = 90000;
const USER_AGENT =
  'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36';

const TIMED_OUT = Symbol('timeout');
const FAILED = Symbol('failed');

function withTimeout(promise, ms) {
  let timer;
  const wrapped = Promise.resolve(promise).catch(() => FAILED);
  const timeout = new Promise((resolve) => {
    timer = setTimeout(() => resolve(TIMED_OUT), ms);
  });
  return Promise.race([wrapped, timeout]).finally(() => clearTimeout(timer));
}

const cleanUrlStr = (url) => String(url || '').split('#')[0].trim();
const isHttpUrl = (url) => /^https?:\/\//i.test(url);
const makeSafeId = (url) => crypto.createHash('sha1').update(url).digest('hex').slice(0, 16);

function isExcludedHost(urlStr) {
  try {
    return EXCLUDED_HOSTS.has(new URL(urlStr).hostname);
  } catch {
    return true;
  }
}

const OUT_DIR = path.resolve('site');
const FILES_DIR = path.join(OUT_DIR, 'files');
fs.mkdirSync(FILES_DIR, { recursive: true });

const manifest = {};
const noQueryMap = new Map();
const allRequestedUrls = new Set();
const fallbackUrls = new Set();
const directStreams = new Set();
const triedDownloadUrls = new Set();
const scannedFiles = new Set();
const failedResponses = [];
const inFlightUrls = new Set();

let finalUrl = TARGET_URL;
let finalOrigin = TARGET_ORIGIN;
let savedCount = 0;
let savedBytes = 0;
let inFlight = 0;
let lastActivityMs = Date.now();
let phase = 'Baslatiliyor';

function isVersionedSameOriginUrl(u) {
  if (u.origin !== TARGET_ORIGIN && u.origin !== finalOrigin) return false;
  return !u.search || /^\?v=[a-zA-Z0-9_-]+$/.test(u.search);
}

function indexNoQuery(urlStr, entry) {
  try {
    const u = new URL(urlStr);
    if (!isVersionedSameOriginUrl(u) || (u.pathname === '/' && !u.search)) return;
    const nq = `${u.origin}${u.pathname}`;
    if (!noQueryMap.has(nq)) noQueryMap.set(nq, entry);
  } catch {}
}

function getAliasFromNoQuery(urlStr) {
  try {
    const u = new URL(urlStr);
    if (!isVersionedSameOriginUrl(u)) return null;
    const ext = path.extname(u.pathname).toLowerCase();
    if (!ext || ext === '.html' || ext === '.htm') return null;
    return noQueryMap.get(`${u.origin}${u.pathname}`) || null;
  } catch {
    return null;
  }
}

function getExt(urlStr, contentType = '') {
  const ct = contentType.toLowerCase();
  if (ct.includes('text/css')) return '.css';
  if (ct.includes('text/html')) return '.html';
  if (ct.includes('wasm')) return '.wasm';
  if (ct.includes('font/woff2')) return '.woff2';
  if (ct.includes('font/woff')) return '.woff';
  try {
    const ext = path.extname(new URL(urlStr).pathname).split('?')[0].toLowerCase().replace(/[^a-z0-9.]/g, '');
    if (ext && ext.startsWith('.') && ext.length <= 10) return ext;
  } catch {}
  if (ct.includes('javascript')) return '.js';
  if (ct.includes('json')) return '.json';
  if (ct.includes('audio/mpeg')) return '.mp3';
  if (ct.includes('audio/ogg')) return '.ogg';
  if (ct.includes('audio/wav')) return '.wav';
  if (ct.includes('webp')) return '.webp';
  if (ct.includes('png')) return '.png';
  if (ct.includes('jpeg') || ct.includes('jpg')) return '.jpg';
  if (ct.includes('svg')) return '.svg';
  return '.bin';
}

function registerAliases(entry, aliases = []) {
  for (const a of aliases) {
    const ca = cleanUrlStr(a);
    if (isHttpUrl(ca) && !isExcludedHost(ca) && !manifest[ca]) {
      manifest[ca] = entry;
      indexNoQuery(ca, entry);
    }
  }
}

function saveBuffer(url, buffer, contentType = 'application/octet-stream', aliases = []) {
  const cleanUrl = cleanUrlStr(url);
  if (!isHttpUrl(cleanUrl) || isExcludedHost(cleanUrl)) return;
  if (manifest[cleanUrl]) {
    registerAliases(manifest[cleanUrl], aliases);
    return;
  }
  const existing = getAliasFromNoQuery(cleanUrl);
  if (existing) {
    manifest[cleanUrl] = existing;
    registerAliases(existing, aliases);
    return;
  }
  try {
    const id = makeSafeId(cleanUrl);
    const ext = getExt(cleanUrl, contentType);
    const fileName = `${id}${ext}`;
    fs.writeFileSync(path.join(FILES_DIR, fileName), buffer);
    const entry = { id, file: `files/${fileName}`, contentType };
    manifest[cleanUrl] = entry;
    indexNoQuery(cleanUrl, entry);
    registerAliases(entry, aliases);
    savedCount++;
    savedBytes += buffer.length;
    if (savedCount <= 5 || savedCount % 50 === 0 || ext === '.gz') {
      console.log(`  [${savedCount}] ~${(savedBytes / (1024 * 1024)).toFixed(1)} MB -> ${cleanUrl.slice(0, 110)}`);
    }
  } catch (err) {
    console.warn('Kayit hatasi:', cleanUrl, err.message);
  }
}

async function runWithConcurrency(items, limit, worker) {
  if (!items.length) return;
  let index = 0;
  const runners = Array.from({ length: Math.min(limit, items.length) }, async () => {
    while (index < items.length) {
      const current = index++;
      await worker(items[current]);
    }
  });
  await Promise.all(runners);
}

function getFetchHeaders() {
  return { 'User-Agent': USER_AGENT, Referer: finalUrl, Origin: finalOrigin };
}

async function downloadToFile(url, { rejectHtmlForAssets = false, timeoutMs = FETCH_TIMEOUT_MS, retries = 2, recordFailure = false } = {}) {
  const cleanUrl = cleanUrlStr(url);
  if (!isHttpUrl(cleanUrl) || isExcludedHost(cleanUrl) || manifest[cleanUrl]) return false;

  const existing = getAliasFromNoQuery(cleanUrl);
  if (existing) {
    manifest[cleanUrl] = existing;
    return false;
  }

  for (let attempt = 0; attempt <= retries; attempt++) {
    let dest = null;
    try {
      const res = await fetch(cleanUrl, {
        headers: getFetchHeaders(),
        redirect: 'follow',
        signal: AbortSignal.timeout(timeoutMs)
      });

      if (res.status === 404 || res.status === 403 || res.status === 410) {
        if (recordFailure && failedResponses.length < 40) failedResponses.push(`${res.status} ${cleanUrl}`);
        return false;
      }
      if ((res.status === 429 || res.status >= 500) && attempt < retries) {
        await new Promise((r) => setTimeout(r, 500 * (attempt + 1)));
        continue;
      }
      if (!res.ok || !res.body) {
        if (recordFailure && failedResponses.length < 40) failedResponses.push(`${res.status} ${cleanUrl}`);
        return false;
      }

      const rawCt = res.headers.get('content-type') || 'application/octet-stream';
      const ct = rawCt.toLowerCase();
      if (ct.includes('text/event-stream')) return false;

      const resUrl = cleanUrlStr(res.url || cleanUrl);
      const ext = getExt(resUrl, ct);
      if (rejectHtmlForAssets && !cleanUrl.includes('css2') && ext !== '.html' && ext !== '.htm' && ct.includes('text/html')) {
        return false;
      }

      const id = makeSafeId(cleanUrl);
      const fileName = `${id}${ext}`;
      dest = path.join(FILES_DIR, fileName);
      await pipeline(Readable.fromWeb(res.body), fs.createWriteStream(dest));
      const entry = { id, file: `files/${fileName}`, contentType: rawCt };
      manifest[cleanUrl] = entry;
      indexNoQuery(cleanUrl, entry);
      if (resUrl && resUrl !== cleanUrl && !manifest[resUrl]) {
        manifest[resUrl] = entry;
        indexNoQuery(resUrl, entry);
      }
      savedCount++;
      try { savedBytes += fs.statSync(dest).size; } catch {}
      if (ext === '.gz') console.log(`  [.gz INDIRILDI] ${cleanUrl}`);
      return true;
    } catch (err) {
      if (dest && fs.existsSync(dest)) fs.rmSync(dest, { force: true });
      if (attempt < retries) {
        await new Promise((r) => setTimeout(r, 500 * (attempt + 1)));
        continue;
      }
      if (recordFailure && failedResponses.length < 40) failedResponses.push(`ERR(${err.name}) ${cleanUrl}`);
      return false;
    }
  }
  return false;
}

function isInScopePage(href) {
  if (!href) return false;
  try {
    const u = new URL(href);
    if (u.origin !== finalOrigin && u.origin !== TARGET_ORIGIN) return false;
    if (u.pathname !== SCOPE_PATH && !u.pathname.startsWith(`${SCOPE_PATH}/`)) return false;
    if (/logout|signout|cikis/i.test(u.pathname)) return false;
    if (/\.(pdf|zip|rar|exe|png|jpe?g|gif|webp|avif|svg|mp4|webm|mp3|ogg|wav|m4a|flac|css|js|mjs|wasm|gz|br|glb|gltf|bin|woff2?)$/i.test(u.pathname)) {
      return false;
    }
    return true;
  } catch {
    return false;
  }
}

function addCandidateUrl(resolved, outSet) {
  const clean = cleanUrlStr(resolved);
  if (!isHttpUrl(clean) || isExcludedHost(clean)) return;
  try {
    if (!ALLOWED_ORIGINS.has(new URL(clean).origin)) return;
  } catch {
    return;
  }
  if (manifest[clean] || triedDownloadUrls.has(clean)) return;
  const existing = getAliasFromNoQuery(clean);
  if (existing) {
    manifest[clean] = existing;
    return;
  }
  outSet.add(clean);
}

function collectCandidatesFromText(text, srcUrl, ext, outSet) {
  const assetRegex =
    /(?:["'\x60(])((?:\.{0,2}\/|https?:\/\/|\/\/)?[a-zA-Z0-9_./-]{1,180}\.(?:js|mjs|css|wasm|gz|br|glb|gltf|bin|hdr|ktx2|png|jpe?g|webp|avif|svg|ico|mp3|ogg|wav|m4a|flac|mp4|webm|woff2?|ttf|otf|data|json)(?:\?[a-zA-Z0-9_=&%-]{0,120})?)(?:["'\x60)])/gi;
  const cssUrlRegex = /url\(\s*["']?([^"')]+?)["']?\s*\)/gi;

  const tryAdd = (raw) => {
    const cleaned = String(raw || '').replaceAll('&amp;', '&').trim();
    if (!cleaned || cleaned.length < 3 || cleaned.length > 350) return;
    if (/^(data:|blob:|about:|javascript:|mailto:|tel:|#)/i.test(cleaned)) return;
    if (cleaned.includes('${') || cleaned.includes(' ') || cleaned.includes('<') || cleaned.includes('>')) return;

    const isAbs = isHttpUrl(cleaned) || cleaned.startsWith('//');
    let bases = isAbs ? [finalUrl] : [srcUrl, finalUrl, TARGET_URL, `${TARGET_ORIGIN}/`];

    if (!isAbs && !cleaned.startsWith('/') && !cleaned.includes('/')) {
      if (/\.(gz|br|bin|json|data|wasm|glb|gltf)(\?|$)/i.test(cleaned)) {
        bases = [...bases, `${TARGET_ORIGIN}/sehir/veri/`, `${TARGET_ORIGIN}/veri/`];
      } else if (/\.(mp3|ogg|wav|m4a|flac)(\?|$)/i.test(cleaned)) {
        bases = [...bases, `${TARGET_ORIGIN}/sehir/ses/`, `${TARGET_ORIGIN}/ses/`];
      } else if (/\.(webp|png|jpe?g|svg)(\?|$)/i.test(cleaned)) {
        bases = [
          ...bases,
          `${TARGET_ORIGIN}/sehir/veri/`,
          `${TARGET_ORIGIN}/sehir/veri/reklam/`,
          `${TARGET_ORIGIN}/sehir/gorsel/`,
          `${TARGET_ORIGIN}/sehir/reklam/`,
          `${TARGET_ORIGIN}/gorsel/`,
          `${TARGET_ORIGIN}/reklam/`
        ];
      } else if (/\.js(\?|$)/i.test(cleaned)) {
        bases = [...bases, `${TARGET_ORIGIN}/sehir/js/`, `${TARGET_ORIGIN}/sehir/js/anitlar/`];
      }
    }

    for (const base of bases) {
      try { addCandidateUrl(new URL(cleaned, base).href, outSet); } catch {}
    }
  };

  if (ext === '.html' || ext === '.htm') {
    const tagRegex = /<(script|img|audio|video|source|link)\b[^>]*>/gi;
    const attrRegex = /\b(?:src|href)\s*=\s*["']([^"']+)["']/gi;
    const relRegex = /\brel\s*=\s*["']([^"']+)["']/i;
    let tagMatch;
    while ((tagMatch = tagRegex.exec(text)) !== null) {
      const tag = tagMatch[0];
      if (tagMatch[1].toLowerCase() === 'link') {
        const rel = (relRegex.exec(tag)?.[1] || '').toLowerCase();
        if (!/\b(stylesheet|icon|apple-touch-icon|preload|modulepreload|manifest)\b/.test(rel)) continue;
      }
      attrRegex.lastIndex = 0;
      let am;
      while ((am = attrRegex.exec(tag)) !== null) tryAdd(am[1]);
    }
  }

  let m;
  if (ext === '.css' || ext === '.html' || ext === '.htm') {
    while ((m = cssUrlRegex.exec(text)) !== null) tryAdd(m[1]);
  }
  while ((m = assetRegex.exec(text)) !== null) tryAdd(m[1]);
}

function collectDynamicTemplateCandidates(outSet) {
  const tplEntries = [];
  const tplSeen = new Set();

  const addTemplate = (prefix, suffix, baseUrl) => {
    try {
      const resolvedPrefix = new URL(prefix || './', baseUrl).href;
      const parsed = new URL(resolvedPrefix);
      if (parsed.origin !== TARGET_ORIGIN && parsed.origin !== finalOrigin) return;
      const key = `${resolvedPrefix}|${suffix.toLowerCase()}`;
      if (tplSeen.has(key)) return;
      tplSeen.add(key);
      tplEntries.push({ prefixUrl: resolvedPrefix, suffix });
    } catch {}
  };

  const defaultBases = [
    [`${finalOrigin}/sehir/js/anitlar/`, '.js'],
    [`${finalOrigin}/sehir/js/semt/`, '.js'],
    [`${finalOrigin}/sehir/js/aya/`, '.js'],
    [`${finalOrigin}/sehir/ses/`, '.mp3'],
    [`${finalOrigin}/sehir/ses/`, '.ogg'],
    [`${finalOrigin}/sehir/ses/`, '.wav'],
    [`${finalOrigin}/sehir/veri/`, '.webp'],
    [`${finalOrigin}/sehir/veri/`, '.gz'],
    [`${finalOrigin}/sehir/veri/`, '.json'],
    [`${finalOrigin}/sehir/veri/`, '.bin'],
    [`${finalOrigin}/sehir/veri/reklam/`, '.webp'],
    [`${finalOrigin}/sehir/reklam/`, '.webp']
  ];
  for (const [p, s] of defaultBases) addTemplate(p, s, finalUrl);

  const tokensByCategory = { js: new Set(), audio: new Set(), data: new Set() };
  const tplBacktickRe =
    /\x60([^\x60$\n]{0,80})\$\{[^}\n]{1,60}\}([^\x60$\n]{0,30}\.(?:js|mjs|mp3|ogg|wav|m4a|webp|png|jpe?g|svg|gz|br|bin|json|glb|gltf))\x60/gi;
  const tplConcatRe =
    /["']([^"'+\n]{1,80})["']\s*\+\s*[a-zA-Z0-9_.$()[\]]+\s*\+\s*["']([^"'+\n]{0,30}\.(?:js|mjs|mp3|ogg|wav|m4a|webp|png|jpe?g|svg|gz|br|bin|json|glb|gltf))["']/gi;
  const tokenRe = /["'\x60]([a-zA-Z0-9][a-zA-Z0-9_-]{1,50})["'\x60]/g;

  const seenFiles = new Set();
  for (const [srcUrl, entry] of Object.entries(manifest)) {
    if (seenFiles.has(entry.file)) continue;
    seenFiles.add(entry.file);

    let parsedSrc;
    try { parsedSrc = new URL(srcUrl); } catch { continue; }
    if (parsedSrc.origin !== TARGET_ORIGIN && parsedSrc.origin !== finalOrigin) continue;

    const ext = path.extname(entry.file).toLowerCase();
    if (!['.js', '.mjs', '.json'].includes(ext)) continue;

    const fullPath = path.join(OUT_DIR, entry.file);
    let text;
    try {
      if (fs.statSync(fullPath).size > MAX_SCAN_BYTES) continue;
      text = fs.readFileSync(fullPath, 'utf-8');
    } catch {
      continue;
    }

    const baseCandidates = [srcUrl, TARGET_URL, `${finalOrigin}/sehir/`];
    let tm;
    tplBacktickRe.lastIndex = 0;
    while ((tm = tplBacktickRe.exec(text)) !== null) {
      for (const b of baseCandidates) addTemplate(tm[1], tm[2], b);
    }
    tplConcatRe.lastIndex = 0;
    while ((tm = tplConcatRe.exec(text)) !== null) {
      for (const b of baseCandidates) addTemplate(tm[1], tm[2], b);
    }

    const lowPath = parsedSrc.pathname.toLowerCase();
    const isAnit = /(anit|semt|sehir|harita|yer|oyun|baslangic|dunya|katman|rota|detay|aya)/i.test(lowPath) || text.includes('anitlar/');
    const isAudio = /(ses|audio|sfx|kulak|araba|dalis|hreklam|oyun|ezan)/i.test(lowPath) || text.includes('ses/');
    const isData = /(veri|doku|malzeme|reklam|gorsel|cephe|cati|zemin|bina|sehir|harita|oyun|baslangic|materyal)/i.test(lowPath) || text.includes('veri/') || text.includes('reklam/');

    if (!isAnit && !isAudio && !isData) continue;

    tokenRe.lastIndex = 0;
    let m;
    while ((m = tokenRe.exec(text)) !== null) {
      const tok = m[1];
      if (IGNORE_TOKENS.has(tok.toLowerCase()) || /^[0-9]+$/.test(tok)) continue;
      if (/^[0-9a-f]{6}$/i.test(tok) && !tok.includes('_') && !tok.includes('-')) continue;
      if (tok === tok.toUpperCase() && !/^R-\d+$/i.test(tok) && tok.length > 3) continue;

      if (isAnit) tokensByCategory.js.add(tok);
      if (isAudio) tokensByCategory.audio.add(tok);
      if (isData) tokensByCategory.data.add(tok);
    }
  }

  for (const { prefixUrl, suffix } of tplEntries) {
    const lowSuf = suffix.toLowerCase();
    const pool = (lowSuf.endsWith('.js') || lowSuf.endsWith('.mjs'))
      ? tokensByCategory.js
      : /\.(mp3|ogg|wav|m4a)$/.test(lowSuf)
        ? tokensByCategory.audio
        : tokensByCategory.data;
    for (const tok of pool) addCandidateUrl(`${prefixUrl}${tok}${suffix}`, outSet);
  }
}

async function discoverReferencedAssets() {
  const discoveryStart = Date.now();
  let totalBudgetLeft = MAX_DISCOVERED_FETCHES;

  for (let pass = 1; pass <= MAX_DISCOVERY_PASSES; pass++) {
    if (totalBudgetLeft <= 0 || Date.now() - discoveryStart > MAX_DISCOVERY_MS) break;

    const candidates = new Set();
    for (const [srcUrl, entry] of Object.entries(manifest)) {
      if (scannedFiles.has(entry.file)) continue;
      try {
        if (!ALLOWED_ORIGINS.has(new URL(srcUrl).origin)) continue;
      } catch { continue; }

      const ext = path.extname(entry.file).toLowerCase();
      if (!['.html', '.htm', '.js', '.mjs', '.css', '.json'].includes(ext)) continue;
      scannedFiles.add(entry.file);

      const fullPath = path.join(OUT_DIR, entry.file);
      try {
        if (fs.statSync(fullPath).size > MAX_SCAN_BYTES) continue;
        const text = fs.readFileSync(fullPath, 'utf-8');
        collectCandidatesFromText(text, srcUrl, ext, candidates);
      } catch {}
    }

    if (pass <= 3) collectDynamicTemplateCandidates(candidates);

    const list = [...candidates].slice(0, totalBudgetLeft);
    if (list.length === 0) {
      console.log(`Kod ici tarama (Tur ${pass}): yeni aday yok.`);
      break;
    }

    console.log(`Kod ici tarama (Tur ${pass}): ${list.length} yeni aday deneniyor...`);
    totalBudgetLeft -= list.length;
    for (const u of list) triedDownloadUrls.add(u);

    let fetched = 0;
    let done = 0;
    await runWithConcurrency(list, PROBE_CONCURRENCY, async (url) => {
      if (Date.now() - discoveryStart > MAX_DISCOVERY_MS) return;
      const isDataFile = /\.(gz|br|bin|wasm|glb|gltf|mp3|ogg|wav)(\?|$)/i.test(url);
      const ok = await downloadToFile(url, {
        rejectHtmlForAssets: true,
        timeoutMs: isDataFile ? 90000 : 12000,
        retries: isDataFile ? 1 : 0
      });
      done++;
      if (ok) fetched++;
      if (done % 250 === 0 || done === list.length) {
        console.log(`  Tur ${pass} ilerleme: ${done}/${list.length} (eklenen: ${fetched})`);
      }
    });
    console.log(`Tur ${pass} bitti. Eklenen dosya: ${fetched}`);
    if (fetched === 0) break;
  }
}

function rewriteSavedTextFiles() {
  const allMappings = [];
  const externalOnlyMappings = [];
  for (const origUrl of Object.keys(manifest)) {
    try {
      const u = new URL(origUrl);
      if (u.pathname === '/' && !u.search) continue;
      const localPath = `/_r/${u.protocol.slice(0, -1)}/${u.host}${u.pathname}${u.search}`;
      allMappings.push([origUrl, localPath]);
      if (u.origin !== TARGET_ORIGIN && u.origin !== finalOrigin) externalOnlyMappings.push([origUrl, localPath]);
    } catch {}
  }
  allMappings.sort((a, b) => b[0].length - a[0].length);
  externalOnlyMappings.sort((a, b) => b[0].length - a[0].length);

  const rewrittenPaths = new Set();
  let updated = 0;
  for (const entry of Object.values(manifest)) {
    if (rewrittenPaths.has(entry.file)) continue;
    rewrittenPaths.add(entry.file);
    const ext = path.extname(entry.file).toLowerCase();
    const isJs = ext === '.js' || ext === '.mjs';
    if (!['.html', '.htm', '.css', '.js', '.mjs'].includes(ext)) continue;

    const fullPath = path.join(OUT_DIR, entry.file);
    try {
      if (fs.statSync(fullPath).size > MAX_SCAN_BYTES) continue;
      let content = fs.readFileSync(fullPath, 'utf-8');
      const original = content;
      const isHtml = ext === '.html' || ext === '.htm';
      for (const [origUrl, localPath] of (isJs ? externalOnlyMappings : allMappings)) {
        if (content.includes(origUrl)) content = content.replaceAll(origUrl, localPath);
        if (isHtml && origUrl.includes('&')) {
          const escOrig = origUrl.replaceAll('&', '&amp;');
          const escLocal = localPath.replaceAll('&', '&amp;');
          if (content.includes(escOrig)) content = content.replaceAll(escOrig, escLocal);
        }
      }
      if (content !== original) {
        fs.writeFileSync(fullPath, content, 'utf-8');
        updated++;
      }
    } catch {}
  }
  console.log(`Yerel /_r/ yoluna donusturulen dosya sayisi: ${updated}`);
}

async function waitForNetworkSettle(page, maxWaitMs) {
  const start = Date.now();
  while (Date.now() - start < maxWaitMs) {
    if (inFlight === 0 && Date.now() - lastActivityMs >= IDLE_AFTER_LOAD_MS) return;
    await page.waitForTimeout(1500);
  }
}

async function triggerInteractions(page) {
  const selectors = [
    'button:has-text("Başla")', 'button:has-text("Oyna")', 'button:has-text("Keşfet")',
    'button:has-text("Play")', 'button:has-text("Start")', 'button:has-text("Enter")',
    '.play', '#play', 'canvas'
  ];
  for (const frame of page.frames()) {
    for (const sel of selectors) {
      const loc = frame.locator(sel).first();
      if ((await withTimeout(loc.isVisible(), 1500)) !== true) continue;
      await withTimeout(loc.click({ timeout: 2000, force: true }), 2500);
      await page.waitForTimeout(500);
    }
  }
  await withTimeout(page.mouse.move(640, 360), 1500);
  await withTimeout(page.keyboard.press('Enter'), 1500);
  await withTimeout(page.keyboard.press('Space'), 1500);
  await withTimeout(page.keyboard.down('KeyW'), 1500);
  await page.waitForTimeout(1500);
  await withTimeout(page.keyboard.up('KeyW'), 1500);
}

const heartbeat = setInterval(() => {
  console.log(`[DURUM] ${phase} | Kaydedilen: ${savedCount} (~${(savedBytes / (1024 * 1024)).toFixed(1)} MB) | Aktif: ${inFlight} | Istek: ${allRequestedUrls.size}`);
}, 15000);
heartbeat.unref();

(async () => {
  const startMs = Date.now();
  phase = 'Tarayici baslatiliyor';

  const browser = await chromium.launch({
    headless: true,
    args: [
      '--use-gl=angle',
      '--use-angle=swiftshader',
      '--enable-unsafe-swiftshader',
      '--ignore-gpu-blocklist',
      '--disable-gpu-sandbox',
      '--autoplay-policy=no-user-gesture-required'
    ]
  });

  const context = await browser.newContext({
    ignoreHTTPSErrors: true,
    userAgent: USER_AGENT,
    viewport: { width: 1280, height: 720 },
    serviceWorkers: 'block'
  });

  const page = await context.newPage();
  const pendingSaves = [];

  context.on('request', (req) => {
    const url = cleanUrlStr(req.url());
    if (!isHttpUrl(url) || isExcludedHost(url) || req.resourceType() === 'eventsource') return;
    if (req.resourceType() === 'document') {
      try {
        const u = new URL(url);
        if (u.origin !== TARGET_ORIGIN && u.origin !== finalOrigin) return;
      } catch { return; }
    }
    allRequestedUrls.add(url);
    lastActivityMs = Date.now();
  });

  context.on('requestfailed', (req) => {
    const url = cleanUrlStr(req.url());
    if (!isHttpUrl(url) || isExcludedHost(url) || req.resourceType() === 'eventsource') return;
    fallbackUrls.add(url);
    lastActivityMs = Date.now();
  });

  context.on('response', (response) => {
    const cleanUrl = cleanUrlStr(response.url());
    const status = response.status();
    if (!isHttpUrl(cleanUrl) || isExcludedHost(cleanUrl)) return;
    lastActivityMs = Date.now();

    const resourceType = response.request().resourceType();
    let parsedRes;
    try { parsedRes = new URL(cleanUrl); } catch { return; }
    if (resourceType === 'document' && parsedRes.origin !== TARGET_ORIGIN && parsedRes.origin !== finalOrigin) return;
    if (resourceType !== 'document') ALLOWED_ORIGINS.add(parsedRes.origin);

    const aliases = [];
    let r = response.request();
    while (r) {
      const ru = cleanUrlStr(r.url());
      if (isHttpUrl(ru) && !isExcludedHost(ru) && !aliases.includes(ru)) aliases.push(ru);
      r = r.redirectedFrom();
    }

    if (status >= 400) {
      if (status === 429 || status >= 500) {
        fallbackUrls.add(cleanUrl);
        for (const a of aliases) fallbackUrls.add(a);
      } else if (failedResponses.length < 40) {
        failedResponses.push(`${status} ${cleanUrl}`);
      }
      return;
    }

    const headers = response.headers();
    const contentType = (headers['content-type'] || '').toLowerCase();
    const contentLength = parseInt(headers['content-length'] || '0', 10);
    if (contentType.includes('text/event-stream') || resourceType === 'eventsource') return;

    const isLarge =
      (contentType.startsWith('video/') || contentType.startsWith('audio/') ||
        /\.(mp4|webm|mp3|ogg|wav|m4a|flac|glb|bin|gz|data)(\?|$)/i.test(cleanUrl)) &&
      contentLength > 15 * 1024 * 1024;

    if (status === 206 || isLarge) {
      directStreams.add(cleanUrl);
      return;
    }
    if (status < 200 || status >= 300) return;

    if (manifest[cleanUrl]) {
      registerAliases(manifest[cleanUrl], aliases);
      return;
    }
    if (inFlightUrls.has(cleanUrl)) return;

    inFlightUrls.add(cleanUrl);
    inFlight++;

    pendingSaves.push((async () => {
      try {
        const res = await withTimeout(response.body(), BODY_TIMEOUT_MS);
        if (res === TIMED_OUT || res === FAILED) {
          fallbackUrls.add(cleanUrl);
          for (const a of aliases) fallbackUrls.add(a);
          return;
        }
        saveBuffer(cleanUrl, res, headers['content-type'] || 'application/octet-stream', aliases);
        lastActivityMs = Date.now();
      } finally {
        inFlight--;
        inFlightUrls.delete(cleanUrl);
      }
    })());
  });

  const queue = [TARGET_URL];
  const visitedPages = new Set();

  while (queue.length > 0 && visitedPages.size < MAX_PAGES) {
    if (Date.now() - startMs > MAX_SCAN_TOTAL_MS) break;
    const currentUrl = cleanUrlStr(queue.shift());
    if (visitedPages.has(currentUrl)) continue;
    visitedPages.add(currentUrl);

    phase = `Sayfa aciliyor (${visitedPages.size}/${MAX_PAGES})`;
    console.log(`Taraniyor (${visitedPages.size}/${MAX_PAGES}): ${currentUrl}`);
    await withTimeout(page.goto(currentUrl, { waitUntil: 'domcontentloaded', timeout: 60000 }), 65000);

    if (visitedPages.size === 1 && isHttpUrl(page.url())) {
      finalUrl = cleanUrlStr(page.url());
      finalOrigin = new URL(finalUrl).origin;
      ALLOWED_ORIGINS.add(finalOrigin);
    }

    phase = 'Ilk yukleme ve .gz verileri bekleniyor';
    lastActivityMs = Date.now();
    await waitForNetworkSettle(page, MAX_PAGE_WAIT_MS);

    phase = 'Etkilesimler deneniyor';
    await withTimeout(triggerInteractions(page), 30000);

    phase = 'Anit/ses/doku yuklenmesi bekleniyor';
    lastActivityMs = Date.now();
    await waitForNetworkSettle(page, 90000);

    const domAssets = await withTimeout(
      page.evaluate(() => {
        const urls = [];
        document
          .querySelectorAll('script[src], img[src], video[src], audio[src], source[src], link[rel~="stylesheet"][href], link[rel~="icon"][href], link[rel~="preload"][href], link[rel~="modulepreload"][href], link[rel~="manifest"][href]')
          .forEach((el) => {
            const val = el.currentSrc || el.src || el.href;
            if (val) urls.push(val);
          });
        return urls;
      }),
      10000
    );
    if (Array.isArray(domAssets)) {
      for (const u of domAssets) {
        const cu = cleanUrlStr(u);
        if (isHttpUrl(cu) && !isExcludedHost(cu)) allRequestedUrls.add(cu);
      }
    }

    const links = await withTimeout(
      page.evaluate(() => [...document.querySelectorAll('a[href]')].map((a) => a.href).filter(Boolean)),
      10000
    );
    if (Array.isArray(links)) {
      for (const l of links) {
        if (isInScopePage(l) && !visitedPages.has(cleanUrlStr(l))) queue.push(l);
      }
    }
  }

  phase = 'Bekleyen yanitlar tamamlaniyor';
  await withTimeout(Promise.allSettled(pendingSaves), 120000);

  phase = 'Tarayici kapatiliyor';
  if ((await withTimeout(browser.close(), 10000)) === TIMED_OUT) {
    try { browser.process()?.kill('SIGKILL'); } catch {}
  }

  for (const extra of EXTRA_URLS) fallbackUrls.add(cleanUrlStr(extra));

  phase = 'Eksik istekler indiriliyor';
  const missingList = [...new Set([...allRequestedUrls, ...fallbackUrls, ...directStreams])].filter(
    (s) => isHttpUrl(s) && !isExcludedHost(s) && !manifest[s]
  );
  console.log(`Eksik / yeniden indirilecek URL sayisi: ${missingList.length}`);
  for (const u of missingList) triedDownloadUrls.add(u);

  let mDone = 0;
  let mOk = 0;
  await runWithConcurrency(missingList, CONCURRENCY, async (s) => {
    const isExtra = EXTRA_URLS.includes(s);
    const ok = await downloadToFile(s, { rejectHtmlForAssets: isExtra, timeoutMs: 120000, retries: 2, recordFailure: !isExtra });
    mDone++;
    if (ok) mOk++;
    if (mDone % 50 === 0 || mDone === missingList.length) {
      console.log(`  Eksik indirme: ${mDone}/${missingList.length} (basarili: ${mOk})`);
    }
  });

  phase = 'Kod ici ve dinamik sablon referanslari taraniyor';
  await discoverReferencedAssets();

  phase = 'URL donusumu yapiliyor';
  rewriteSavedTextFiles();

  clearInterval(heartbeat);

  fs.writeFileSync(path.join(OUT_DIR, 'meta.json'), JSON.stringify({ finalUrl, finalOrigin, capturedAt: new Date().toISOString() }, null, 2));
  fs.writeFileSync(path.join(OUT_DIR, 'manifest.json'), JSON.stringify(manifest, null, 2));
  fs.writeFileSync(path.join(OUT_DIR, 'streams.txt'), [...directStreams].join('\n'));

  const extCounts = {};
  const origins = new Set();
  const uniqueFiles = new Set();
  const gzFiles = [];
  let totalBytes = 0;

  for (const [origUrl, entry] of Object.entries(manifest)) {
    try { origins.add(new URL(origUrl).origin); } catch {}
    if (/\.gz(\?|$)/i.test(origUrl)) gzFiles.push(origUrl);
    if (uniqueFiles.has(entry.file)) continue;
    uniqueFiles.add(entry.file);
    const ext = path.extname(entry.file).toLowerCase() || '(uzantisiz)';
    extCounts[ext] = (extCounts[ext] || 0) + 1;
    try { totalBytes += fs.statSync(path.join(OUT_DIR, entry.file)).size; } catch {}
  }

  console.log(`Son adres: ${finalUrl}`);
  console.log(`Toplam tekil dosya: ${uniqueFiles.size} (~${(totalBytes / (1024 * 1024)).toFixed(1)} MB)`);
  console.log('Alan adlari:', [...origins].join(', '));
  console.log('Indirilen .gz dosyalari:', gzFiles.length ? gzFiles.join(', ') : '(yok)');
  console.log('Uzanti dagilimi:', JSON.stringify(extCounts, null, 2));
  if (failedResponses.length > 0) console.log('Basarisiz yanitlar (ilk 40):\n' + failedResponses.join('\n'));

  if (uniqueFiles.size === 0) process.exit(1);
  process.exit(0);
})();
