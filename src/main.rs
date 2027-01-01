#![windows_subsystem = "windows"]

use serde_json::Value;
use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::thread;
use std::time::Duration;
use tao::{
    dpi::LogicalSize,
    event::{Event, WindowEvent},
    event_loop::{ControlFlow, EventLoop},
    window::WindowBuilder,
};
use wry::WebViewBuilder;

const DEFAULT_URL: &str = "https://istanbulsimulator.com/sehir/";
const DEFAULT_ORIGIN: &str = "https://istanbulsimulator.com";
const DEFAULT_START_PATH: &str = "/sehir/";
const PREFERRED_PORT: u16 = 41743;

const INIT_JS_TEMPLATE: &str = r#"
(() => {
  const LOCAL_ORIGIN = "__LOCAL_ORIGIN__";

  function rewriteUrl(raw) {
    if (typeof raw !== "string" || !raw) return raw;
    if (/^(data:|blob:|about:|javascript:|#)/i.test(raw)) return raw;
    if (raw.startsWith(LOCAL_ORIGIN) || raw.startsWith("/_r/")) return raw;
    let u;
    try {
      u = new URL(raw, window.location.href);
    } catch {
      return raw;
    }
    if (u.protocol !== "http:" && u.protocol !== "https:") return raw;
    if (u.origin === LOCAL_ORIGIN) return raw;
    return `${LOCAL_ORIGIN}/_r/${u.protocol.slice(0, -1)}/${u.host}${u.pathname}${u.search}`;
  }

  const origFetch = window.fetch.bind(window);
  window.fetch = function(input, init) {
    if (typeof input === "string") {
      return origFetch(rewriteUrl(input), init);
    }
    if (input instanceof URL) {
      return origFetch(rewriteUrl(input.href), init);
    }
    if (typeof Request !== "undefined" && input instanceof Request) {
      const nextUrl = rewriteUrl(input.url);
      if (nextUrl !== input.url) {
        try {
          return origFetch(new Request(nextUrl, input), init);
        } catch {
          return origFetch(nextUrl, init);
        }
      }
    }
    return origFetch(input, init);
  };

  const origXhrOpen = XMLHttpRequest.prototype.open;
  XMLHttpRequest.prototype.open = function(method, url, ...rest) {
    return origXhrOpen.call(this, method, rewriteUrl(typeof url === "string" ? url : String(url)), ...rest);
  };

  const origSetAttr = Element.prototype.setAttribute;
  Element.prototype.setAttribute = function(name, value) {
    if (typeof name === "string" && (name.toLowerCase() === "src" || name.toLowerCase() === "href")) {
      value = rewriteUrl(String(value));
    }
    return origSetAttr.call(this, name, value);
  };

  const patchProp = (proto, prop) => {
    try {
      const desc = Object.getOwnPropertyDescriptor(proto, prop);
      if (!desc || !desc.set || !desc.get) return;
      Object.defineProperty(proto, prop, {
        configurable: true,
        enumerable: desc.enumerable,
        get() { return desc.get.call(this); },
        set(v) { return desc.set.call(this, rewriteUrl(String(v))); }
      });
    } catch {}
  };
  patchProp(HTMLImageElement.prototype, "src");
  patchProp(HTMLScriptElement.prototype, "src");
  patchProp(HTMLMediaElement.prototype, "src");
  patchProp(HTMLSourceElement.prototype, "src");
  patchProp(HTMLLinkElement.prototype, "href");

  window.open = () => null;

  // WebGL baglaminda MSAA kapat + aktif DX11 renderer bilgisini kaydet
  let activeGl = null;
  const origGetContext = HTMLCanvasElement.prototype.getContext;
  HTMLCanvasElement.prototype.getContext = function(type, attrs) {
    if (type === "webgl" || type === "webgl2" || type === "experimental-webgl") {
      attrs = Object.assign({}, attrs || {}, {
        antialias: false,
        preserveDrawingBuffer: false,
        powerPreference: "high-performance"
      });
      const ctx = origGetContext.call(this, type, attrs);
      if (ctx && !activeGl) activeGl = ctx;
      return ctx;
    }
    return origGetContext.call(this, type, attrs);
  };

  // GPU yuk azaltici (F7: render olcegi, F8: FPS siniri, F9: DX11 bilgisi, F11: tam ekran)
  const NATIVE_DPR = window.devicePixelRatio || 1;
  const SCALE_KEY = "__dx11_render_scale";
  const FPS_KEY = "__dx11_fps_cap";

  let renderScale = parseFloat(localStorage.getItem(SCALE_KEY) || "0.75");
  if (![1, 0.75, 0.5].includes(renderScale)) renderScale = 0.75;

  let fpsCap = parseInt(localStorage.getItem(FPS_KEY) || "60", 10);
  if (![60, 30, 0].includes(fpsCap)) fpsCap = 60;

  try {
    Object.defineProperty(window, "devicePixelRatio", {
      configurable: true,
      get() { return Math.min(NATIVE_DPR, renderScale); }
    });
  } catch {}

  const nativeRAF = window.requestAnimationFrame.bind(window);
  const nativeCAF = window.cancelAnimationFrame.bind(window);
  let nextId = 1;
  const rafQueue = new Map();
  let scheduled = false;
  let timerId = 0;
  let innerRafId = 0;
  let lastTs = 0;

  function flush(now) {
    scheduled = false;
    innerRafId = 0;
    timerId = 0;
    lastTs = now;
    const batch = Array.from(rafQueue.values());
    rafQueue.clear();
    for (const cb of batch) {
      try { cb(now); } catch (err) { console.error(err); }
    }
  }

  function schedule() {
    if (scheduled) return;
    scheduled = true;
    if (fpsCap <= 0) {
      innerRafId = nativeRAF(flush);
      return;
    }
    const interval = 1000 / fpsCap;
    const elapsed = performance.now() - lastTs;
    if (elapsed >= interval - 1) {
      innerRafId = nativeRAF(flush);
    } else {
      timerId = setTimeout(() => {
        if (scheduled) innerRafId = nativeRAF(flush);
      }, Math.max(1, interval - elapsed));
    }
  }

  window.requestAnimationFrame = function(cb) {
    const id = nextId++;
    rafQueue.set(id, cb);
    schedule();
    return id;
  };
  window.cancelAnimationFrame = function(id) {
    rafQueue.delete(id);
    if (rafQueue.size === 0 && scheduled) {
      scheduled = false;
      if (timerId) { clearTimeout(timerId); timerId = 0; }
      if (innerRafId) { nativeCAF(innerRafId); innerRafId = 0; }
    }
  };

  if (window.top === window.self) {
    let toastTimer = 0;
    const showToast = (msg, ms = 2600) => {
      let el = document.getElementById("__gpu_toast");
      if (!el) {
        el = document.createElement("div");
        el.id = "__gpu_toast";
        el.style.cssText =
          "position:fixed;right:14px;bottom:14px;z-index:2147483647;padding:8px 12px;" +
          "background:rgba(15,15,20,0.88);color:#fff;font:12px/1.35 sans-serif;" +
          "border:1px solid rgba(255,255,255,0.22);border-radius:6px;pointer-events:none;max-width:75vw;";
        (document.body || document.documentElement).appendChild(el);
      }
      el.textContent = msg;
      el.style.display = "block";
      clearTimeout(toastTimer);
      toastTimer = setTimeout(() => { el.style.display = "none"; }, ms);
    };

    window.addEventListener("keydown", (e) => {
      if (e.key === "F7") {
        e.preventDefault();
        renderScale = renderScale === 0.75 ? 0.5 : renderScale === 0.5 ? 1 : 0.75;
        localStorage.setItem(SCALE_KEY, String(renderScale));
        window.dispatchEvent(new Event("resize"));
        showToast(`Render olcegi: ${Math.round(renderScale * 100)}% (F7)`);
      } else if (e.key === "F8") {
        e.preventDefault();
        fpsCap = fpsCap === 60 ? 30 : fpsCap === 30 ? 0 : 60;
        localStorage.setItem(FPS_KEY, String(fpsCap));
        showToast(`FPS siniri: ${fpsCap === 0 ? "Limitsiz" : fpsCap + " FPS"} (F8)`);
      } else if (e.key === "F9") {
        e.preventDefault();
        try {
          const gl = activeGl;
          const ext = gl && gl.getExtension("WEBGL_debug_renderer_info");
          const renderer = ext ? gl.getParameter(ext.UNMASKED_RENDERER_WEBGL) : "WebGL baglami henuz acilmadi";
          showToast(`GPU: ${renderer}`, 5000);
        } catch {
          showToast("GPU bilgisi okunamadi");
        }
      } else if (e.key === "F11") {
        e.preventDefault();
        if (!document.fullscreenElement) {
          document.documentElement.requestFullscreen?.().catch(() => {});
        } else {
          document.exitFullscreen?.().catch(() => {});
        }
      }
    }, true);
  }
})();
"#;

#[derive(Clone)]
struct ManifestEntry {
    file: String,
    content_type: String,
}

struct AppState {
    canonical_site_dir: Option<PathBuf>,
    effective_url: String,
    effective_origin: String,
    start_path: String,
    exact_map: HashMap<String, ManifestEntry>,
    no_query_map: HashMap<String, ManifestEntry>,
    has_manifest: bool,
    port: u16,
}

fn parse_scheme_host_path(url: &str) -> Option<(String, String, String)> {
    let (scheme, rest) = url.split_once("://")?;
    let scheme_lower = scheme.to_ascii_lowercase();
    if scheme_lower != "http" && scheme_lower != "https" {
        return None;
    }
    let clean = rest.split('#').next().unwrap_or(rest);
    let (host, path_and_query) = match clean.find(|c| c == '/' || c == '?') {
        Some(idx) => {
            if clean.as_bytes()[idx] == b'?' {
                (&clean[..idx], format!("/{}", &clean[idx..]))
            } else {
                (&clean[..idx], clean[idx..].to_string())
            }
        }
        None => (clean, "/".to_string()),
    };
    if host.is_empty() {
        return None;
    }
    Some((scheme_lower, host.to_string(), path_and_query))
}

fn strip_hash(url: &str) -> &str {
    url.split('#').next().unwrap_or(url)
}

fn toggle_slash(s: &str) -> String {
    if s.ends_with('/') && s.len() > 1 {
        s[..s.len() - 1].to_string()
    } else {
        format!("{s}/")
    }
}

fn toggle_www(url: &str) -> Option<String> {
    let (scheme, host, pq) = parse_scheme_host_path(url)?;
    let new_host = if let Some(stripped) = host.strip_prefix("www.") {
        stripped.to_string()
    } else {
        format!("www.{host}")
    };
    Some(format!("{scheme}://{new_host}{pq}"))
}

fn toggle_scheme(url: &str) -> Option<String> {
    let (scheme, host, pq) = parse_scheme_host_path(url)?;
    let new_scheme = if scheme == "https" { "http" } else { "https" };
    Some(format!("{new_scheme}://{host}{pq}"))
}

impl AppState {
    fn load(site_dir: PathBuf, port: u16) -> Self {
        let mut effective_url = DEFAULT_URL.to_string();
        let mut effective_origin = DEFAULT_ORIGIN.to_string();
        let mut start_path = DEFAULT_START_PATH.to_string();

        let meta_path = site_dir.join("meta.json");
        if let Ok(meta_text) = fs::read_to_string(&meta_path) {
            if let Ok(meta) = serde_json::from_str::<Value>(&meta_text) {
                if let Some(final_url) = meta.get("finalUrl").and_then(|v| v.as_str()) {
                    if let Some((scheme, host, pq)) = parse_scheme_host_path(final_url) {
                        effective_url = final_url.to_string();
                        effective_origin = format!("{scheme}://{host}");
                        start_path = pq;
                    }
                }
            }
        }

        let mut exact_map = HashMap::new();
        let mut no_query_map = HashMap::new();
        let mut has_manifest = false;

        let manifest_path = site_dir.join("manifest.json");
        if let Ok(raw_text) = fs::read_to_string(&manifest_path) {
            if let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(&raw_text) {
                has_manifest = !obj.is_empty();
                for (orig_url, val) in obj {
                    let file = match val.get("file").and_then(|v| v.as_str()) {
                        Some(f) => f.to_string(),
                        None => continue,
                    };
                    let content_type = val
                        .get("contentType")
                        .and_then(|v| v.as_str())
                        .unwrap_or("application/octet-stream")
                        .to_string();
                    let entry = ManifestEntry { file, content_type };
                    let no_q = strip_hash(&orig_url).split('?').next().unwrap_or(&orig_url).to_string();
                    no_query_map.entry(no_q).or_insert_with(|| entry.clone());
                    exact_map.insert(strip_hash(&orig_url).to_string(), entry);
                }
            }
        }

        Self {
            canonical_site_dir: fs::canonicalize(&site_dir).ok(),
            effective_url,
            effective_origin,
            start_path,
            exact_map,
            no_query_map,
            has_manifest,
            port,
        }
    }

    fn lookup_direct(&self, url: &str) -> Option<&ManifestEntry> {
        let clean = strip_hash(url);
        if let Some(e) = self.exact_map.get(clean) {
            return Some(e);
        }
        let alt = toggle_slash(clean);
        if let Some(e) = self.exact_map.get(&alt) {
            return Some(e);
        }
        let no_q = clean.split('?').next().unwrap_or(clean);
        if let Some(e) = self.no_query_map.get(no_q) {
            return Some(e);
        }
        let alt_no_q = toggle_slash(no_q);
        self.no_query_map.get(&alt_no_q)
    }

    fn find_entry(&self, url: &str) -> Option<&ManifestEntry> {
        if let Some(e) = self.lookup_direct(url) {
            return Some(e);
        }
        if let Some(www_alt) = toggle_www(url) {
            if let Some(e) = self.lookup_direct(&www_alt) {
                return Some(e);
            }
        }
        if let Some(scheme_alt) = toggle_scheme(url) {
            if let Some(e) = self.lookup_direct(&scheme_alt) {
                return Some(e);
            }
            if let Some(both_alt) = toggle_www(&scheme_alt) {
                if let Some(e) = self.lookup_direct(&both_alt) {
                    return Some(e);
                }
            }
        }
        None
    }
}

fn mime_by_ext(ext: &str) -> &'static str {
    match ext {
        "html" | "htm" => "text/html; charset=utf-8",
        "js" | "mjs" => "application/javascript; charset=utf-8",
        "css" => "text/css; charset=utf-8",
        "json" => "application/json; charset=utf-8",
        "geojson" => "application/geo+json; charset=utf-8",
        "xml" => "application/xml; charset=utf-8",
        "wasm" => "application/wasm",
        "svg" => "image/svg+xml",
        "png" => "image/png",
        "jpg" | "jpeg" => "image/jpeg",
        "gif" => "image/gif",
        "webp" => "image/webp",
        "avif" => "image/avif",
        "ico" => "image/x-icon",
        "woff" => "font/woff",
        "woff2" => "font/woff2",
        "ttf" => "font/ttf",
        "otf" => "font/otf",
        "mp3" => "audio/mpeg",
        "wav" => "audio/wav",
        "ogg" => "audio/ogg",
        "m4a" => "audio/mp4",
        "flac" => "audio/flac",
        "mp4" => "video/mp4",
        "webm" => "video/webm",
        "m3u8" => "application/vnd.apple.mpegurl",
        "ts" => "video/mp2t",
        "glb" => "model/gltf-binary",
        "gltf" => "model/gltf+json",
        "pbf" | "mvt" => "application/x-protobuf",
        _ => "application/octet-stream",
    }
}

fn resolve_content_type(raw_ct: &str, file_path: &Path) -> String {
    let ext = file_path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    let raw_lower = raw_ct.to_ascii_lowercase();

    if ext == "wasm" {
        return "application/wasm".to_string();
    }
    if (ext == "js" || ext == "mjs")
        && (raw_lower.is_empty()
            || raw_lower.contains("octet-stream")
            || raw_lower.contains("text/plain"))
    {
        return "application/javascript; charset=utf-8".to_string();
    }
    if ext == "gltf" && (raw_lower.is_empty() || raw_lower.contains("octet-stream")) {
        return "model/gltf+json".to_string();
    }
    if ext == "glb" && (raw_lower.is_empty() || raw_lower.contains("octet-stream")) {
        return "model/gltf-binary".to_string();
    }
    if raw_lower.is_empty() || raw_lower.contains("octet-stream") {
        return mime_by_ext(&ext).to_string();
    }
    raw_ct.to_string()
}

struct HttpRequest {
    method: String,
    target: String,
    range: Option<String>,
    accept: String,
}

fn read_http_request(stream: &mut TcpStream) -> Option<HttpRequest> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let mut buf = Vec::with_capacity(2048);
    let mut tmp = [0u8; 2048];
    let header_end = loop {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&tmp[..n]);
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break pos;
        }
        if buf.len() > 65536 {
            return None;
        }
    };

    let header_text = String::from_utf8_lossy(&buf[..header_end]);
    let mut lines = header_text.split("\r\n");
    let req_line = lines.next()?;
    let mut parts = req_line.split_whitespace();
    let method = parts.next()?.to_string();
    let target = parts.next()?.to_string();

    let mut range = None;
    let mut accept = String::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            let key = k.trim().to_ascii_lowercase();
            let val = v.trim();
            if key == "range" {
                range = Some(val.to_string());
            } else if key == "accept" {
                accept = val.to_ascii_lowercase();
            }
        }
    }

    Some(HttpRequest {
        method,
        target,
        range,
        accept,
    })
}

fn parse_byte_range(range: &str, total: u64) -> Option<(u64, u64)> {
    let spec = range.strip_prefix("bytes=")?.split(',').next()?.trim();
    let (start_s, end_s) = spec.split_once('-')?;
    if total == 0 || (start_s.is_empty() && end_s.is_empty()) {
        return None;
    }
    if start_s.is_empty() {
        let suffix: u64 = end_s.trim().parse().ok()?;
        if suffix == 0 {
            return None;
        }
        return Some((total.saturating_sub(suffix), total - 1));
    }
    let start: u64 = start_s.trim().parse().ok()?;
    if start >= total {
        return None;
    }
    let end = if end_s.trim().is_empty() {
        total - 1
    } else {
        end_s.trim().parse::<u64>().ok()?.min(total - 1)
    };
    if start > end {
        return None;
    }
    Some((start, end))
}

fn common_headers(port: u16) -> String {
    let origin = format!("http://127.0.0.1:{port}");
    format!(
        "Access-Control-Allow-Origin: *\r\n\
         Access-Control-Allow-Methods: GET, HEAD, OPTIONS\r\n\
         Access-Control-Allow-Headers: *\r\n\
         Cross-Origin-Resource-Policy: cross-origin\r\n\
         Cross-Origin-Opener-Policy: same-origin\r\n\
         Cross-Origin-Embedder-Policy: require-corp\r\n\
         Content-Security-Policy: default-src 'self' {origin} data: blob: 'unsafe-inline' 'unsafe-eval' 'wasm-unsafe-eval'; \
         img-src 'self' {origin} data: blob:; media-src 'self' {origin} data: blob:; \
         font-src 'self' {origin} data: blob:; connect-src 'self' {origin} data: blob:; \
         worker-src 'self' {origin} data: blob:;\r\n\
         Connection: close\r\n"
    )
}

fn write_simple(stream: &mut TcpStream, status: &str, content_type: &str, body: &[u8], port: u16) {
    let head = format!(
        "HTTP/1.1 {status}\r\n\
         Content-Type: {content_type}\r\n\
         Content-Length: {}\r\n\
         {}",
        body.len(),
        common_headers(port)
    );
    let _ = stream.write_all(head.as_bytes());
    let _ = stream.write_all(b"\r\n");
    if !body.is_empty() {
        let _ = stream.write_all(body);
    }
}

fn copy_len(file: &mut File, stream: &mut TcpStream, mut remaining: u64) {
    let mut chunk = [0u8; 65536];
    while remaining > 0 {
        let to_read = remaining.min(chunk.len() as u64) as usize;
        match file.read(&mut chunk[..to_read]) {
            Ok(0) => break,
            Ok(n) => {
                if stream.write_all(&chunk[..n]).is_err() {
                    break;
                }
                remaining -= n as u64;
            }
            Err(ref e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
}

fn handle_client(mut stream: TcpStream, state: Arc<AppState>) {
    let req = match read_http_request(&mut stream) {
        Some(r) => r,
        None => return,
    };

    if req.method == "OPTIONS" {
        write_simple(&mut stream, "204 No Content", "text/plain", b"", state.port);
        return;
    }

    if !state.has_manifest {
        let msg = "<html><body style='background:#111;color:#eee;font-family:sans-serif;padding:40px'>\
                   <h2>site/manifest.json bulunamadi</h2>\
                   <p>Lutfen indirdiginiz ZIP dosyasindaki <b>site</b> klasorunu bu EXE ile ayni klasorde tutun.</p>\
                   </body></html>";
        write_simple(&mut stream, "500 Internal Server Error", "text/html; charset=utf-8", msg.as_bytes(), state.port);
        return;
    }

    let entry = if let Some(rest) = req.target.strip_prefix("/_r/") {
        rest.split_once('/').and_then(|(proto, remainder)| {
            if proto == "http" || proto == "https" {
                state.find_entry(&format!("{proto}://{remainder}"))
            } else {
                None
            }
        })
    } else {
        let full = format!("{}{}", state.effective_origin, req.target);
        let direct = state.find_entry(&full);
        if direct.is_some() {
            direct
        } else {
            let pathname = req.target.split('?').next().unwrap_or("/");
            let has_ext = Path::new(pathname).extension().is_some();
            if req.accept.contains("text/html") && !has_ext {
                state
                    .find_entry(&state.effective_url)
                    .or_else(|| state.find_entry(DEFAULT_URL))
                    .or_else(|| state.find_entry(&format!("{}/", state.effective_origin)))
            } else {
                None
            }
        }
    };

    let entry = match entry {
        Some(e) => e,
        None => {
            let body = format!("Offline arsivde bulunamadi: {}", req.target);
            write_simple(&mut stream, "404 Not Found", "text/plain; charset=utf-8", body.as_bytes(), state.port);
            return;
        }
    };

    let base_dir = match &state.canonical_site_dir {
        Some(b) => b,
        None => {
            write_simple(&mut stream, "404 Not Found", "text/plain; charset=utf-8", b"site klasoru eksik", state.port);
            return;
        }
    };

    let candidate = base_dir.join(&entry.file);
    let file_path = match fs::canonicalize(&candidate) {
        Ok(p) if p.starts_with(base_dir) => p,
        _ => {
            write_simple(&mut stream, "404 Not Found", "text/plain; charset=utf-8", b"Dosya eksik", state.port);
            return;
        }
    };

    let mut file = match File::open(&file_path) {
        Ok(f) => f,
        Err(_) => {
            write_simple(&mut stream, "404 Not Found", "text/plain; charset=utf-8", b"Dosya okunamadi", state.port);
            return;
        }
    };

    let total = match file.metadata() {
        Ok(m) => m.len(),
        Err(_) => {
            write_simple(&mut stream, "500 Internal Server Error", "text/plain; charset=utf-8", b"Meta hatasi", state.port);
            return;
        }
    };

    let content_type = resolve_content_type(&entry.content_type, &file_path);

    if let Some(range_hdr) = &req.range {
        if let Some((start, end)) = parse_byte_range(range_hdr, total) {
            let len = end - start + 1;
            let head = format!(
                "HTTP/1.1 206 Partial Content\r\n\
                 Content-Type: {content_type}\r\n\
                 Accept-Ranges: bytes\r\n\
                 Content-Range: bytes {start}-{end}/{total}\r\n\
                 Content-Length: {len}\r\n\
                 {}\r\n",
                common_headers(state.port)
            );
            let _ = stream.write_all(head.as_bytes());
            if req.method != "HEAD" && file.seek(SeekFrom::Start(start)).is_ok() {
                copy_len(&mut file, &mut stream, len);
            }
            return;
        } else {
            let head = format!(
                "HTTP/1.1 416 Range Not Satisfiable\r\n\
                 Content-Range: bytes */{total}\r\n\
                 Content-Length: 0\r\n\
                 {}\r\n",
                common_headers(state.port)
            );
            let _ = stream.write_all(head.as_bytes());
            return;
        }
    }

    let head = format!(
        "HTTP/1.1 200 OK\r\n\
         Content-Type: {content_type}\r\n\
         Accept-Ranges: bytes\r\n\
         Content-Length: {total}\r\n\
         {}\r\n",
        common_headers(state.port)
    );
    let _ = stream.write_all(head.as_bytes());
    if req.method != "HEAD" {
        copy_len(&mut file, &mut stream, total);
    }
}

fn main() -> wry::Result<()> {
    if let Ok(local_app_data) = std::env::var("LOCALAPPDATA") {
        let data_dir = PathBuf::from(local_app_data).join("IstanbulSehirDX11Tam");
        let _ = fs::create_dir_all(&data_dir);
        std::env::set_var("WEBVIEW2_USER_DATA_FOLDER", data_dir);
    }
    // WebView2'yi dogrudan donanim hizlandirmali DirectX 11 (ANGLE D3D11) yoluna kilitle
    std::env::set_var(
        "WEBVIEW2_ADDITIONAL_BROWSER_ARGUMENTS",
        "--autoplay-policy=no-user-gesture-required --use-gl=angle --use-angle=d3d11 --enable-gpu-rasterization --ignore-gpu-blocklist",
    );

    let exe_dir = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().map(|d| d.to_path_buf()))
        .unwrap_or_else(|| PathBuf::from("."));
    let site_dir = exe_dir.join("site");

    let listener = TcpListener::bind(("127.0.0.1", PREFERRED_PORT))
        .or_else(|_| TcpListener::bind(("127.0.0.1", 0)))
        .expect("Yerel HTTP sunucusu baslatilamadi");
    let port = listener.local_addr().expect("Port okunamadi").port();

    let state = Arc::new(AppState::load(site_dir, port));
    let local_origin = format!("http://127.0.0.1:{port}");
    let start_url = format!("{local_origin}{}", state.start_path);

    let server_state = Arc::clone(&state);
    thread::spawn(move || {
        for incoming in listener.incoming().flatten() {
            let st = Arc::clone(&server_state);
            thread::spawn(move || handle_client(incoming, st));
        }
    });

    let init_js = INIT_JS_TEMPLATE.replace("__LOCAL_ORIGIN__", &local_origin);
    let nav_origin = local_origin.clone();

    let event_loop = EventLoop::new();
    let window = WindowBuilder::new()
        .with_title("Istanbul Sehir (DX11 Tam Surum | F7: Olcek | F8: FPS | F9: GPU | F11: Tam Ekran)")
        .with_inner_size(LogicalSize::new(1280.0, 720.0))
        .build(&event_loop)
        .expect("Pencere olusturulamadi");

    let _webview = WebViewBuilder::new()
        .with_url(&start_url)
        .with_devtools(true)
        .with_initialization_script(&init_js)
        .with_navigation_handler(move |url| {
            url.starts_with(&nav_origin)
                || url.starts_with("data:")
                || url.starts_with("blob:")
                || url == "about:blank"
        })
        .build(&window)?;

    event_loop.run(move |event, _, control_flow| {
        *control_flow = ControlFlow::Wait;
        if let Event::WindowEvent {
            event: WindowEvent::CloseRequested,
            ..
        } = event
        {
            *control_flow = ControlFlow::Exit;
        }
    });
}
