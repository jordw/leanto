// Run a built page's scripts against a stub DOM, as a smoke test: the first
// render, then every click, input and change handler once. This is not a
// browser (the dev image has none): it checks that the page's script and the
// generated code it calls run without throwing, not that anything is drawn
// right. Usage: node demo/smoke.mjs <built page.html>
import fs from "node:fs"; import vm from "node:vm";
const file = process.argv[2];
const html = fs.readFileSync(file, "utf8");
const scripts = [...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map((m) => m[1]);
// what the markup says about ids
const meta = new Map();
for (const m of html.matchAll(/<(\w+)([^>]*?)\sid="([^"]+)"([^>]*)>/g)) {
  const attrs = m[2] + " " + m[4];
  const val = /\bvalue="([^"]*)"/.exec(attrs);
  meta.set(m[3], { tag: m[1].toUpperCase(), value: val ? val[1] : undefined, type: (/\btype="([^"]*)"/.exec(attrs) || [])[1] });
}
for (const m of html.matchAll(/<select[^>]*\sid="([^"]+)"[^>]*>([\s\S]*?)<\/select>/g)) {
  const o = /<option\b([^>]*)>([^<]*)/.exec(m[2]);
  if (o) { meta.get(m[1]).value = (/\bvalue="([^"]*)"/.exec(o[1]) || [])[1] ?? o[2]; meta.get(m[1]).text = o[2]; }
}
const handlers = []; const errors = []; let made = 0;
class El {
  constructor(tag = "DIV", id = null) {
    this.tagName = tag; this.id = id; this.children = []; this._attrs = {}; this.style = new Proxy({}, { get: (t, k) => (k === "setProperty" ? () => {} : t[k] ?? ""), set: (t, k, v) => ((t[k] = v), true) });
    this.dataset = {}; this._cls = new Set(); this._html = ""; this.textContent = ""; this.hidden = false; this.disabled = false; this.checked = false;
    const mm = id && meta.get(id); this._value = mm && mm.value !== undefined ? mm.value : ""; this.type = mm ? mm.type : undefined;
    this.classList = { add: (...c) => c.forEach((x) => this._cls.add(x)), remove: (...c) => c.forEach((x) => this._cls.delete(x)), toggle: (c, f) => { const on = f === undefined ? !this._cls.has(c) : f; on ? this._cls.add(c) : this._cls.delete(c); return on; }, contains: (c) => this._cls.has(c) };
  }
  get className() { return [...this._cls].join(" "); } set className(v) { this._cls = new Set(String(v).split(/\s+/).filter(Boolean)); }
  get value() { return this._value; } set value(v) { this._value = String(v); }
  get innerHTML() { return this._html; }
  set innerHTML(v) { this._html = String(v); this.children = []; for (const m of this._html.matchAll(/<option\b([^>]*)>([^<]*)/g)) { const o = new El("OPTION"); o._value = (/\bvalue="([^"]*)"/.exec(m[1]) || [])[1] ?? m[2]; o.textContent = m[2]; this.children.push(o); } if (this.tagName === "SELECT" && this.children[0]) this._value = this.children[0]._value; }
  get firstChild() { return this.children[0] ?? null; } get lastChild() { return this.children.at(-1) ?? null; } get parentNode() { return new El(); } get parentElement() { return new El(); }
  get options() { return this.children; } get selectedOptions() { const t = new El("OPTION"); t.textContent = meta.get(this.id)?.text ?? ""; return [t]; } get selectedIndex() { return 0; } get nextSibling() { return null; }
  appendChild(c) { this.children.push(c); if (this.tagName === "SELECT" && this.children.length === 1) this._value = c._value ?? c.value ?? ""; return c; }
  append(...cs) { cs.forEach((c) => this.children.push(c)); } prepend(...cs) { cs.forEach((c) => this.children.unshift(c)); } insertBefore(c) { this.children.push(c); return c; } replaceChildren(...cs) { this.children = cs; }
  removeChild(c) { return c; } remove() {} focus() {} blur() {} select() {} click() {} scrollIntoView() {}
  setAttribute(k, v) { this._attrs[k] = String(v); } getAttribute(k) { return this._attrs[k] ?? null; } removeAttribute(k) { delete this._attrs[k]; } hasAttribute(k) { return k in this._attrs; }
  addEventListener(t, f) { handlers.push({ el: this, t, f }); } removeEventListener() {} dispatchEvent() { return true; }
  querySelector() { return new El(); } querySelectorAll() { return []; } closest() { return null; } contains() { return false; }
  getBoundingClientRect() { return { x: 0, y: 0, left: 0, top: 0, width: 600, height: 400, right: 600, bottom: 400 }; }
  getContext() { return new Proxy({}, { get: () => () => ({}) }); } getTotalLength() { return 100; } animate() { return { finished: Promise.resolve() }; }
  get clientWidth() { return 600; } get clientHeight() { return 400; } get offsetWidth() { return 600; } get offsetHeight() { return 400; } get scrollHeight() { return 400; }
  set scrollTop(v) {} get scrollTop() { return 0; }
}
const byId = new Map(); const getById = (id) => { if (!byId.has(id)) byId.set(id, new El(meta.get(id)?.tag ?? "DIV", id)); return byId.get(id); };
const doc = new El("DOCUMENT"); const body = new El("BODY");
Object.assign(doc, { getElementById: getById, createElement: (t) => new El(t.toUpperCase()), createElementNS: (_, t) => new El(t.toUpperCase()), createTextNode: (t) => { const e = new El("#text"); e.textContent = t; return e; }, body, documentElement: new El("HTML"), head: new El("HEAD"), activeElement: new El(), hidden: false, title: "", readyState: "complete", createDocumentFragment: () => new El("FRAGMENT") });
const win = { document: doc, addEventListener() {}, removeEventListener() {}, matchMedia: () => ({ matches: false, addEventListener() {}, addListener() {} }), innerWidth: 1000, innerHeight: 800, devicePixelRatio: 1, location: { hash: "", search: "", href: "http://x/", pathname: "/" }, history: { replaceState() {}, pushState() {} }, localStorage: { getItem: () => null, setItem() {}, removeItem() {} }, sessionStorage: { getItem: () => null, setItem() {}, removeItem() {} }, navigator: { clipboard: { writeText: async () => {} }, userAgent: "smoke" }, getComputedStyle: () => ({ getPropertyValue: () => "" }), requestAnimationFrame: () => 1, cancelAnimationFrame() {}, setTimeout: () => 1, clearTimeout() {}, setInterval: () => 1, clearInterval() {}, performance: { now: () => 0 }, scrollTo() {}, alert() {}, confirm: () => true, open() {}, MutationObserver: class { observe() {} disconnect() {} }, ResizeObserver: class { observe() {} disconnect() {} }, IntersectionObserver: class { observe() {} disconnect() {} }, CSS: { escape: (s) => s }, Event: class { constructor(t) { this.type = t; } }, CustomEvent: class { constructor(t) { this.type = t; } }, HTMLElement: El, Element: El, Node: El, URL, URLSearchParams, Blob: class {}, FileReader: class {}, console, TextEncoder, TextDecoder, structuredClone, queueMicrotask, BigInt, Math, JSON, Date };
win.window = win; win.self = win; win.globalThis = win;
const ctx = vm.createContext(win);
let step = "load";
try {
  scripts.forEach((s, i) => { step = `script ${i}`; vm.runInContext(s, ctx, { filename: `${file}#${i}`, timeout: 60000 }); });
} catch (e) { errors.push(`${step}: ${e && e.stack ? (e.message + " @ " + e.stack.split("\n").slice(0, 6).join(" | ")) : e}`); }
const first = errors.length;
// fire every handler once
const fire = (h, extra = {}) => { const ev = { type: h.t, target: h.el, currentTarget: h.el, key: "Enter", preventDefault() {}, stopPropagation() {}, clientX: 5, clientY: 5, ...extra };
  try { const r = h.f.call(h.el, ev); if (r && r.catch) r.catch((e) => errors.push(`${h.t} on ${h.el.id || h.el.tagName}: ${e}`)); } catch (e) { errors.push(`${h.t} on ${h.el.id || h.el.tagName}: ${e && e.stack ? e.stack.split("\n").slice(0, 3).join(" | ") : e}`); } };
if (!first) for (const h of [...handlers]) if (["click", "input", "change", "pointerdown", "mousedown", "keydown", "submit"].includes(h.t)) fire(h);
console.log(`${file.split("/").pop()}: ${scripts.length} scripts, ${handlers.length} listeners, ${errors.length ? errors.length + " ERRORS" : "ok"}`);
for (const e of errors.slice(0, 8)) console.log("   " + e.slice(0, 400));
process.exit(errors.length ? 1 : 0);
