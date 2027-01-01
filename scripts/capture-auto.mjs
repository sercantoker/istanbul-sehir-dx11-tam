import { chromium } from 'playwright';
import fs from 'fs';
import path from 'path';
import crypto from 'crypto';
import { Readable } from 'stream';
import { pipeline } from 'stream/promises';

const TARGET_URL = 'https://istanbulsimulator.com/sehir/';
const TARGET_PARSED = new URL(TARGET_URL);
const TARGET_ORIGIN = TARGET_PARSED.origin;
const SCOPE_PATH = '/sehir';

const EXTRA_URLS = [
  'https://cdn.tailwindcss.com/?plugins=forms,container-queries'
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

const MAX_PAGES = 6;
const MAX_SCAN_TOTAL_MS = 6 * 60 * 1000;
const MAX_PAGE_WAIT_MS = 120 * 1000;
const IDLE_AFTER_LOAD_MS = 8000;
const MAX_PLAYLIST_SEGMENTS = 1500;
const MAX_DISCOVERED_FETCHES = 6000;
const MAX_DISCOVERY_MS = 12 * 60 * 1000;
const MAX_DISCOVERY_PASSES = 8;
const MAX_SCAN_BYTES = 10 * 1024 * 1024;
const CONCURRENCY = 8;
const FETCH_TIMEOUT_MS = 25000;
const BODY_TIMEOUT_MS = 30000;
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

function cleanUrlStr(url) {
  return String(url || '').split('#')[0].trim();
}

function isHttpUrl(url) {
  return /^https?:\/\//i.test(url);
}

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
const m3u8Urls = new Set();
const visitedPlaylists = new Set();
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

function isVersionedSameOriginUrl(urlObj) {
  if (urlObj.origin !== TARGET_ORIGIN && urlObj.origin !== finalOrigin) return false;
  return !urlObj.search || /^\?v=[a-zA-Z0-9_-]+$/.test(urlObj.search);
}

function indexNoQuery(urlStr, entry) {
  try {
    const u = new URL(urlStr);
    if (!isVersionedSameOriginUrl(u)) return;
    if (u.pathname === '/' && !u.search) return;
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

const makeSafeId = (url) =>
  crypto.createHash('sha1').update(url).digest('hex').slice(0, 16);

function getExt(urlStr, contentType = '') {
  const ct = contentType.toLowerCase();
  if (ct.includes('text/css')) return '.css';
  if (ct.includes('text/html')) return '.html';
  if (ct.includes('mpegurl')) return '.m3u8';
  if (ct.includes('wasm')) return '.wasm';
  if (ct.includes('font/woff2')) return '.woff2';
  if (ct.includes('font/woff')) return '.woff';
  try {
    const rawExt = path.extname(new URL(urlStr).pathname).split('?')[0].toLowerCase();
    const ext = rawExt.replace(/[^a-z0-9.]/g, '');
    if (ext && ext.startsWith('.') && ext.length <= 10) return ext;
  } catch {}
  if (ct.includes('javascript')) return '.js';
  if (ct.includes('json')) return '.json';
  if (ct.includes('mp2t')) return '.ts';
  if (ct.includes('mp4')) return '.mp4';
  if (ct.includes('webm')) return '.webm';
  if (ct.includes('audio/mpeg')) return '.mp3';
  if (ct.includes('audio/ogg')) return '.ogg';
  if (ct.includes('audio/wav')) return '.wav';
  if (ct.includes('png')) return '.png';
  if (ct.includes('jpeg') || ct.includes('jpg')) return '.jpg';
  if (ct.includes('webp')) return '.webp';
  if (ct.includes('avif')) return '.avif';
  if (ct.includes('svg')) return '.svg';
  if (ct.includes('gltf-binary')) return '.glb';
  if (ct.includes('gltf+json')) return '.gltf';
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
    if (savedCount <= 5 || savedCount % 50 === 0) {
      console.log(
        `  [${savedCount}] ~${(savedBytes / (1024 * 1024)).toFixed(1)} MB -> ${cleanUrl.slice(0, 110)}`
      );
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

async function downloadToFile(
  url,
  { rejectHtmlForAssets = false, timeoutMs = FETCH_TIMEOUT_MS, retries = 2, recordFailure = false } = {}
) {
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

      if ((res.status === 429 || res.status >= 500) && attempt < retries) {
        await new Promise((r) => setTimeout(r, 600 * (attempt + 1)));
        continue;
      }

      if (!res.ok || !res.body) {
        if (recordFailure && failedResponses.length < 40) {
          failedResponses.push(`${res.status} ${cleanUrl}`);
        }
        return false;
      }

      const rawCt = res.headers.get('content-type') || 'application/octet-stream';
      const ct = rawCt.toLowerCase();
      if (ct.includes('text/event-stream')) return false;

      const resUrl = cleanUrlStr(res.url || cleanUrl);
      const ext = getExt(resUrl, ct);
      if (
        rejectHtmlForAssets &&
        !cleanUrl.includes('css2') &&
        ext !== '.html' &&
        ext !== '.htm' &&
        ct.includes('text/html')
      ) {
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
      try {
        savedBytes += fs.statSync(dest).size;
      } catch {}
      return true;
    } catch (err) {
      if (dest && fs.existsSync(dest)) fs.rmSync(dest, { force: true });
      if (attempt < retries) {
        await new Promise((r) => setTimeout(r, 600 * (attempt + 1)));
        continue;
      }
      if (recordFailure && failedResponses.length < 40) {
        failedResponses.push(`ERR(${err.name}) ${cleanUrl}`);
      }
      return false;
    }
  }
  return false;
}

async function fetchM3u8AndSegments(playlistUrl) {
  const cleanUrl = cleanUrlStr(playlistUrl);
  if (visitedPlaylists.has(cleanUrl)) return;
  visitedPlaylists.add(cleanUrl);
  try {
    const res = await fetch(cleanUrl, {
      headers: getFetchHeaders(),
      signal: AbortSignal.timeout(FETCH_TIMEOUT_MS)
    });
    if (!res.ok) return;
    const text = await res.text();
    const contentType = res.headers.get('content-type') || 'application/vnd.apple.mpegurl';
    const lines = text.split(/\r?\n/);
    const rewrittenLines = [];
    const childPlaylists = [];
    const segments = [];

    for (const rawLine of lines) {
      const line = rawLine.trim();
      if (!line) {
        rewrittenLines.push(rawLine);
        continue;
      }
      if (line.startsWith('#')) {
        rewrittenLines.push(
          line.replace(/URI="([^"]+)"/gi, (_, uri) => {
            try {
              const abs = new URL(uri, cleanUrl).href;
              if (/\.m3u8(\?|$)/i.test(abs)) childPlaylists.push(abs);
              else segments.push(abs);
              return `URI="${abs}"`;
            } catch {
              return `URI="${uri}"`;
            }
          })
        );
        continue;
      }
      try {
        const abs = new URL(line, cleanUrl).href;
        rewrittenLines.push(abs);
        if (/\.m3u8(\?|$)/i.test(abs)) childPlaylists.push(abs);
        else segments.push(abs);
      } catch {
        rewrittenLines.push(rawLine);
      }
    }

    saveBuffer(cleanUrl, Buffer.from(rewrittenLines.join('\n'), 'utf-8'), contentType);
    for (const child of childPlaylists) await fetchM3u8AndSegments(child);
    await runWithConcurrency(segments.slice(0, MAX_PLAYLIST_SEGMENTS), CONCURRENCY, (seg) =>
      downloadToFile(seg)
    );
  } catch (err) {
    console.warn('Playlist hatasi:', cleanUrl, err.message);
  }
}

function isInScopePage(href) {
  if (!href) return false;
  try {
    const u = new URL(href);
    if (u.origin !== finalOrigin && u.origin !== TARGET_ORIGIN) return false;
    if (u.pathname !== SCOPE_PATH && !u.pathname.startsWith(`${SCOPE_PATH}/`)) return false;
    if (/logout|signout|cikis/i.test(u.pathname)) return false;
    if (
      /\.(pdf|zip|rar|exe|png|jpe?g|gif|webp|avif|svg|mp4|webm|mp3|ogg|wav|m4a|flac|m3u8|ts|css|js|mjs|wasm|gz|br|glb|gltf|hdr|ktx2|bin|woff2?)$/i.test(
        u.pathname
      )
    ) {
      return false;
    }
    return true;
  } catch {
    return false;
  }
}

function unescapeHtmlEntities(str) {
  return str.replaceAll('&amp;', '&');
}

function collectCandidatesFromText(text, srcUrl, ext, outSet) {
  const assetRegex =
    /(?:["'`(])((?:\.{0,2}\/|https?:\/\/|\/\/)?[a-zA-Z0-9_./-]{1,180}\.(?:js|mjs|css|wasm|gz|br|glb|gltf|bin|hdr|exr|ktx2|dds|basis|obj|mtl|fbx|dae|stl|ply|png|jpe?g|webp|avif|svg|ico|mp3|ogg|wav|m4a|flac|mp4|webm|woff2?|ttf|otf|pck|unityweb|data|json|geojson|topojson|xml|csv|pbf|mvt)(?:\?[a-zA-Z0-9_=&%-]{0,120})?)(?:["'`)])/gi;
  const cssUrlRegex = /url\(\s*["']?([^"')]+?)["']?\s*\)/gi;

  const tryAdd = (raw) => {
    const cleaned = unescapeHtmlEntities((raw || '').trim());
    if (!cleaned || cleaned.length < 3 || cleaned.length > 350) return;
    if (/^(data:|blob:|about:|javascript:|mailto:|tel:|#)/i.test(cleaned)) return;
    if (cleaned.includes('${') || cleaned.includes(' ') || cleaned.includes('<') || cleaned.includes('>')) return;

    const isAbs = isHttpUrl(cleaned) || cleaned.startsWith('//');
    const bases = isAbs ? [finalUrl] : [srcUrl, finalUrl, TARGET_URL, `${TARGET_ORIGIN}/`];
    for (const base of bases) {
      try {
        const resolved = cleanUrlStr(new URL(cleaned, base).href);
        if (!isHttpUrl(resolved) || isExcludedHost(resolved)) continue;
        const parsed = new URL(resolved);
        if (!ALLOWED_ORIGINS.has(parsed.origin)) continue;
        if (manifest[resolved] || triedDownloadUrls.has(resolved)) continue;

        const existing = getAliasFromNoQuery(resolved);
        if (existing) {
          manifest[resolved] = existing;
          continue;
        }
        outSet.add(resolved);
      } catch {}
    }
  };

  if (ext === '.html' || ext === '.htm') {
    const tagRegex = /<(script|img|audio|video|source|link)\b[^>]*>/gi;
    const attrRegex = /\b(?:src|href)\s*=\s*["']([^"']+)["']/gi;
    const relRegex = /\brel\s*=\s*["']([^"']+)["']/i;
    let tagMatch;
    while ((tagMatch = tagRegex.exec(text)) !== null) {
      const tag = tagMatch[0];
      const tagName = tagMatch[1].toLowerCase();
      if (tagName === 'link') {
        const relMatch = relRegex.exec(tag);
        const rel = (relMatch ? relMatch[1] : '').toLowerCase();
        if (!/\b(stylesheet|icon|apple-touch-icon|preload|modulepreload|manifest)\b/.test(rel)) {
          continue;
        }
      }
      attrRegex.lastIndex = 0;
      let am;
      while ((am = attrRegex.exec(tag)) !== null) {
        tryAdd(am[1]);
      }
    }
  }

  let m;
  if (ext === '.css' || ext === '.html' || ext === '.htm') {
    while ((m = cssUrlRegex.exec(text)) !== null) {
      tryAdd(m[1]);
    }
  }
  while ((m = assetRegex.exec(text)) !== null) {
    tryAdd(m[1]);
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
      let srcOrigin;
      try {
        srcOrigin = new URL(srcUrl).origin;
      } catch {
        continue;
      }
      if (!ALLOWED_ORIGINS.has(srcOrigin)) continue;

      const ext = path.extname(entry.file).toLowerCase();
      if (!['.html', '.htm', '.js', '.mjs', '.css', '.json'].includes(ext)) continue;
      scannedFiles.add(entry.file);

      const fullPath = path.join(OUT_DIR, entry.file);
      let stat;
      try {
        stat = fs.statSync(fullPath);
      } catch {
        continue;
      }
      if (stat.size > MAX_SCAN_BYTES) continue;
      try {
        const text = fs.readFileSync(fullPath, 'utf-8');
        collectCandidatesFromText(text, srcUrl, ext, candidates);
      } catch {}
    }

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
    await runWithConcurrency(list, 10, async (url) => {
      if (Date.now() - discoveryStart > MAX_DISCOVERY_MS) return;
      const ok = await downloadToFile(url, { rejectHtmlForAssets: true, timeoutMs: 12000, retries: 1 });
      done++;
      if (ok) fetched++;
      if (done % 100 === 0 || done === list.length) {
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
      if (u.origin !== TARGET_ORIGIN && u.origin !== finalOrigin) {
        externalOnlyMappings.push([origUrl, localPath]);
      }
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
    if (!['.html', '.htm', '.css', '.m3u8', '.js', '.mjs'].includes(ext)) continue;

    const fullPath = path.join(OUT_DIR, entry.file);
    try {
      const stat = fs.statSync(fullPath);
      if (stat.size > MAX_SCAN_BYTES) continue;
      let content = fs.readFileSync(fullPath, 'utf-8');
      const original = content;
      const isHtml = ext === '.html' || ext === '.htm';
      const list = isJs ? externalOnlyMappings : allMappings;

      for (const [origUrl, localPath] of list) {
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
  console.log(`Yerel /_r/ yoluna donusturulen metin/JS dosyasi sayisi: ${updated}`);
}

async function waitForNetworkSettle(page, maxWaitMs) {
  const start = Date.now();
  while (Date.now() - start < maxWaitMs) {
    const idleFor = Date.now() - lastActivityMs;
    if (inFlight === 0 && idleFor >= IDLE_AFTER_LOAD_MS) return;
    await page.waitForTimeout(1500);
  }
}

async function triggerInteractions(page) {
  const startSelectors = [
    'button:has-text("Play")',
    'button:has-text("Start")',
    'button:has-text("Begin")',
    'button:has-text("Enter")',
    'button:has-text("Explore")',
    'button:has-text("Drive")',
    'button:has-text("Launch")',
    'button:has-text("Continue")',
    'button:has-text("Oyna")',
    'button:has-text("Başla")',
    'button:has-text("Keşfet")',
    'button:has-text("Sür")',
    'button:has-text("Uç")',
    '.play',
    '#play',
    'canvas'
  ];

  for (const frame of page.frames()) {
    for (const sel of startSelectors) {
      const loc = frame.locator(sel).first();
      const visible = await withTimeout(loc.isVisible(), 1500);
      if (visible !== true) continue;
      await withTimeout(loc.click({ timeout: 2000, force: true }), 2500);
      await page.waitForTimeout(500);
    }
  }

  await withTimeout(page.mouse.move(640, 360), 1500);
  await withTimeout(page.keyboard.press('Enter'), 1500);
  await page.waitForTimeout(300);
  await withTimeout(page.keyboard.press('Space'), 1500);
  await withTimeout(page.keyboard.down('KeyW'), 1500);
  await page.waitForTimeout(1200);
  await withTimeout(page.keyboard.up('KeyW'), 1500);
}

const heartbeat = setInterval(() => {
  console.log(
    `[DURUM] ${phase} | Kaydedilen: ${savedCount} (~${(savedBytes / (1024 * 1024)).toFixed(1)} MB) | Aktif: ${inFlight} | Istek: ${allRequestedUrls.size}`
  );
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
    if (!isHttpUrl(url) || isExcludedHost(url)) return;
    if (req.resourceType() === 'eventsource') return;
    if (req.resourceType() === 'document') {
      try {
        const u = new URL(url);
        if (u.origin !== TARGET_ORIGIN && u.origin !== finalOrigin) return;
      } catch {
        return;
      }
    }
    allRequestedUrls.add(url);
    lastActivityMs = Date.now();
  });

  context.on('requestfailed', (req) => {
    const url = cleanUrlStr(req.url());
    if (!isHttpUrl(url) || isExcludedHost(url)) return;
    if (req.resourceType() === 'eventsource') return;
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
    try {
      parsedRes = new URL(cleanUrl);
    } catch {
      return;
    }
    if (resourceType === 'document' && parsedRes.origin !== TARGET_ORIGIN && parsedRes.origin !== finalOrigin) {
      return;
    }
    if (resourceType !== 'document') {
      ALLOWED_ORIGINS.add(parsedRes.origin);
    }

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

    if (/\.m3u8(\?|$)/i.test(cleanUrl) || contentType.includes('mpegurl')) {
      m3u8Urls.add(cleanUrl);
    }

    const isLargeBinaryOrMedia =
      (contentType.startsWith('video/') ||
        contentType.startsWith('audio/') ||
        /\.(mp4|webm|mp3|ogg|wav|m4a|flac|glb|bin|gz|pck|unityweb|data)(\?|$)/i.test(cleanUrl)) &&
      contentLength > 15 * 1024 * 1024;

    if (status === 206 || isLargeBinaryOrMedia) {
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

    const task = (async () => {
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
    })();
    pendingSaves.push(task);
  });

  const queue = [TARGET_URL];
  const visitedPages = new Set();

  while (queue.length > 0 && visitedPages.size < MAX_PAGES) {
    if (Date.now() - startMs > MAX_SCAN_TOTAL_MS) {
      console.warn('Genel tarama suresi doldu, indirme asamasina geciliyor.');
      break;
    }
    const currentUrl = cleanUrlStr(queue.shift());
    if (visitedPages.has(currentUrl)) continue;
    visitedPages.add(currentUrl);

    phase = `Sayfa aciliyor (${visitedPages.size}/${MAX_PAGES})`;
    console.log(`Taraniyor (${visitedPages.size}/${MAX_PAGES}): ${currentUrl}`);
    const gotoRes = await withTimeout(
      page.goto(currentUrl, { waitUntil: 'domcontentloaded', timeout: 60000 }),
      65000
    );
    console.log(`  goto sonucu: ${gotoRes === TIMED_OUT ? 'zaman asimi' : gotoRes === FAILED ? 'hata' : 'ok'}`);

    if (visitedPages.size === 1) {
      const landed = page.url();
      if (isHttpUrl(landed)) {
        finalUrl = cleanUrlStr(landed);
        finalOrigin = new URL(finalUrl).origin;
        ALLOWED_ORIGINS.add(finalOrigin);
      }
    }

    phase = 'Ilk yukleme bekleniyor';
    lastActivityMs = Date.now();
    await waitForNetworkSettle(page, MAX_PAGE_WAIT_MS);

    phase = 'Etkilesimler deneniyor';
    await withTimeout(triggerInteractions(page), 30000);

    phase = 'Ek varlik yuklenmesi bekleniyor';
    lastActivityMs = Date.now();
    await waitForNetworkSettle(page, 60000);

    const domAssets = await withTimeout(
      page.evaluate(() => {
        const urls = [];
        document
          .querySelectorAll('script[src], img[src], video[src], audio[src], source[src], link[rel~="stylesheet"][href], link[rel~="icon"][href], link[rel~="apple-touch-icon"][href], link[rel~="preload"][href], link[rel~="modulepreload"][href], link[rel~="manifest"][href]')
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
        if (!isHttpUrl(cu) || isExcludedHost(cu)) continue;
        allRequestedUrls.add(cu);
        if (/\.m3u8(\?|$)/i.test(cu)) m3u8Urls.add(cu);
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

  phase = 'Bekleyen tarayici yanitlari tamamlaniyor';
  await withTimeout(Promise.allSettled(pendingSaves), 90000);

  phase = 'Tarayici kapatiliyor';
  const closeRes = await withTimeout(browser.close(), 10000);
  if (closeRes === TIMED_OUT) {
    try {
      browser.process()?.kill('SIGKILL');
    } catch {}
  }

  for (const extra of EXTRA_URLS) {
    const clean = cleanUrlStr(extra);
    if (/\.m3u8(\?|$)/i.test(clean)) m3u8Urls.add(clean);
    else fallbackUrls.add(clean);
  }

  phase = 'HLS playlistler indiriliyor';
  for (const pl of m3u8Urls) await fetchM3u8AndSegments(pl);

  phase = 'Eksik istek ve stream dosyalari indiriliyor';
  const missingSet = new Set([...allRequestedUrls, ...fallbackUrls, ...directStreams]);
  const missingList = [...missingSet].filter(
    (s) => isHttpUrl(s) && !isExcludedHost(s) && !/\.(m3u8|mpd)(\?|$)/i.test(s) && !manifest[s]
  );
  console.log(`Eksik / yeniden indirilecek URL sayisi: ${missingList.length}`);
  for (const u of missingList) triedDownloadUrls.add(u);

  let mDone = 0;
  let mOk = 0;
  await runWithConcurrency(missingList, CONCURRENCY, async (s) => {
    const ok = await downloadToFile(s, { timeoutMs: 45000, retries: 2, recordFailure: true });
    mDone++;
    if (ok) mOk++;
    if (mDone % 50 === 0 || mDone === missingList.length) {
      console.log(`  Eksik indirme: ${mDone}/${missingList.length} (basarili: ${mOk})`);
    }
  });

  phase = 'Kod ici referanslar taraniyor';
  await discoverReferencedAssets();

  phase = 'URL donusumu yapiliyor';
  rewriteSavedTextFiles();

  clearInterval(heartbeat);

  fs.writeFileSync(
    path.join(OUT_DIR, 'meta.json'),
    JSON.stringify({ finalUrl, finalOrigin, capturedAt: new Date().toISOString() }, null, 2)
  );
  fs.writeFileSync(path.join(OUT_DIR, 'manifest.json'), JSON.stringify(manifest, null, 2));
  fs.writeFileSync(path.join(OUT_DIR, 'streams.txt'), [...m3u8Urls, ...directStreams].join('\n'));

  const extCounts = {};
  const origins = new Set();
  const uniqueFiles = new Set();
  let totalBytes = 0;
  for (const [origUrl, entry] of Object.entries(manifest)) {
    try {
      origins.add(new URL(origUrl).origin);
    } catch {}
    if (uniqueFiles.has(entry.file)) continue;
    uniqueFiles.add(entry.file);
    const ext = path.extname(entry.file).toLowerCase() || '(uzantisiz)';
    extCounts[ext] = (extCounts[ext] || 0) + 1;
    try {
      totalBytes += fs.statSync(path.join(OUT_DIR, entry.file)).size;
    } catch {}
  }

  console.log(`Son adres: ${finalUrl}`);
  console.log(`Toplam tekil dosya: ${uniqueFiles.size} (~${(totalBytes / (1024 * 1024)).toFixed(1)} MB)`);
  console.log('Alan adlari:', [...origins].join(', '));
  console.log('Uzanti dagilimi:', JSON.stringify(extCounts, null, 2));
  if (failedResponses.length > 0) {
    console.log('Basarisiz yanitlar (ilk 40):\n' + failedResponses.join('\n'));
  }

  if (uniqueFiles.size === 0) {
    console.error('Hic dosya indirilemedi. Bot korumasi veya erisim engeli olabilir.');
    process.exit(1);
  }
  process.exit(0);
})();
