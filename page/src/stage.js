/* =====================================================================================
   The stage: one visual vocabulary for all pictures of the page.
     level  horizontal row; level 1 is the top (= power)
     pole   stands on the ground and reaches up to its level
     rod    the midpoint interval (a, b] of a boundary; it drops onto the tallest pole
     slab   one merge, as wide as the runs that it joins, in the colors of these runs
     box    hangs above a run, lg(n/L) + 2 levels deep
   Pictures are redrawn as SVG strings at 1:1 pixel scale.  Values that change are read
   through a Glide store, which lets them move to their new place.
   ===================================================================================== */
const $ = id => document.getElementById(id);
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
const smooth = x => { x = clamp(x, 0, 1); return x * x * (3 - 2 * x); };
const f1 = x => (Math.round(x * 10) / 10).toString();
const fmt = (x, k = 2) => String(+(+x).toFixed(k));
const op = a => (Math.round(clamp(a, 0, 1) * 100) / 100).toString();
const plural = (k, w) => k + " " + w + (k === 1 ? "" : "s");
const WORDS = ["no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"];
const word = k => WORDS[k] || String(k);
const REDUCED = matchMedia("(prefers-reduced-motion: reduce)").matches;

const PAL = ["#0DEDF7", "#E44BFF", "#00D600", "#FF4DA6", "#B5FF00", "#A66BFF", "#FFF033", "#3D8CFF", "#FF5A5A", "#8CFFA9", "#FF9BD0", "#E8C24A", "#73C0FF", "#FFAB73"];
const col = i => PAL[i % PAL.length];
const C = { cyan: "#0DEDF7", lime: "#B5FF00", yellow: "#FFFF00", ink: "#EAF2FF", muted: "#A9BCE8", dark: "#001C6B", red: "#FF6B5A", blue: "#380FFF", green: "#00D600", blueFill: "rgba(56,15,255,.6)", greenFill: "rgba(0,214,0,.4)" };

/* ---------- values that glide ---------- */
const EASE = {
  io: t => t * t * (3 - 2 * t), out: t => 1 - (1 - t) ** 3, lin: t => t,
  bounce: t => { const n = 7.5625, d = 2.75; return t < 1 / d ? n * t * t : t < 2 / d ? n * (t -= 1.5 / d) * t + 0.75 : t < 2.5 / d ? n * (t -= 2.25 / d) * t + 0.9375 : n * (t -= 2.625 / d) * t + 0.984375; }
};
class Glide {
  constructor() { this.m = new Map(); this.now = 0; this.busy = false; this.jump = false; }
  at(e) {
    const p = e.d > 0 ? (this.now - e.t0) / e.d : (this.now >= e.t0 ? 1 : 0);
    if (p >= 1 || e.a === e.b) return e.b;
    this.busy = true; return p <= 0 ? e.a : e.a + (e.b - e.a) * e.f(p);
  }
  /* the current value of `key` on its way to `b`; options: from, dur, wait, ease */
  to(key, b, o) {
    const still = this.jump || REDUCED, dur = still ? 0 : (o && o.dur != null ? o.dur : 260), wait = still ? 0 : (o && o.wait) || 0, f = EASE[(o && o.ease) || "io"];
    let e = this.m.get(key);
    if (!e) this.m.set(key, e = { a: o && o.from != null && !still ? o.from : b, b, t0: this.now + wait, d: dur, f });
    else if (Math.abs(e.b - b) > 1e-9) this.m.set(key, e = { a: this.at(e), b, t0: this.now + wait, d: dur, f });
    else if (still) e.a = e.b;
    return this.at(e);
  }
  forget(...prefixes) { for (const k of [...this.m.keys()]) if (prefixes.some(p => k.startsWith(p))) this.m.delete(k); }
}

/* ---------- pictures ---------- */
const FIGS = [];
class Fig {
  constructor(svgId, draw, say) { this.svg = $(svgId); this.draw = draw; this.say = say; this.g = new Glide(); this.raf = 0; this.W = 0; FIGS.push(this); }
  frame(jump) {
    const w = this.svg.parentNode.clientWidth; if (w < 40) return;
    const W = Math.max(280, Math.floor(w - 22)); if (W !== this.W) { this.W = W; jump = true; }
    this.g.now = performance.now(); this.g.busy = false; this.g.jump = !!jump;
    const out = this.draw(W, this.g);
    this.svg.setAttribute("viewBox", `0 0 ${W} ${f1(out.h)}`); this.svg.style.width = W + "px"; this.svg.style.height = f1(out.h) + "px";
    this.svg.innerHTML = out.html;
    if (this.g.busy && !this.raf) this.raf = requestAnimationFrame(() => { this.raf = 0; this.frame(); });
  }
  paint(jump) { this.frame(jump); if (this.say) this.say(); }
}
const renderAll = jump => FIGS.forEach(f => f.paint(jump));

/* call `go` once, when the element first comes into view */
function whenSeen(el, go, share) {
  if (!window.IntersectionObserver || REDUCED) { go(); return; }
  const io = new IntersectionObserver(es => { if (es.some(e => e.isIntersecting)) { io.disconnect(); go(); } }, { threshold: share || 0.45 });
  io.observe(el);
}

/* tell `f` whenever the element comes into view (true) or leaves it (false) */
function watch(el, f) { if (window.IntersectionObserver) new IntersectionObserver(es => f(es[es.length - 1].isIntersecting), { threshold: 0.2 }).observe(el); else f(true); }

/* ---------- drawing ---------- */
const T = (x, y, s, o) => `<text x="${f1(x)}" y="${f1(y)}" font-size="${(o && o.size) || 13}" text-anchor="${(o && o.anchor) || "middle"}" fill="${(o && o.fill) || C.ink}"` +
  ` font-weight="${(o && o.weight) || 500}"${o && o.op != null ? ` opacity="${op(o.op)}"` : ""}${o && o.halo ? ` stroke="${C.dark}" stroke-width="4" stroke-linejoin="round" paint-order="stroke"` : ""}>${s}</text>`;
const rect = (x, y, w, h, o) => `<rect x="${f1(x)}" y="${f1(y)}" width="${f1(Math.max(0, w))}" height="${f1(Math.max(0, h))}"${o.rx ? ` rx="${o.rx}"` : ""} fill="${o.fill || "none"}"` +
  `${o.stroke ? ` stroke="${o.stroke}" stroke-width="${o.sw || 1}"` : ""}${o.dash ? ` stroke-dasharray="${o.dash}"` : ""}${o.op != null ? ` opacity="${op(o.op)}"` : ""}/>`;
const line = (x1, y1, x2, y2, o) => `<line x1="${f1(x1)}" y1="${f1(y1)}" x2="${f1(x2)}" y2="${f1(y2)}" stroke="${o.stroke}" stroke-width="${o.sw || 1}"${o.cap ? ` stroke-linecap="${o.cap}"` : ""}` +
  `${o.dash ? ` stroke-dasharray="${o.dash}"` : ""}${o.op != null ? ` opacity="${op(o.op)}"` : ""}/>`;

/* level of the pole at position x of the input (0 for the two ends) */
const poleLevel = (pos, n) => { let p = 0; while (p < 40 && Math.abs(pos * 2 ** p / n - Math.round(pos * 2 ** p / n)) > 1e-9) p++; return p; };
/* geometry of a picture: levels 1 .. rows from y0 down, then the ground */
function geometry(W, o) {
  const padL = o.padL != null ? o.padL : 34, padR = o.padR != null ? o.padR : 12, u = (W - padL - padR) / o.n;
  const G = { W, padL, padR, u, n: o.n, rows: o.rows, rowH: o.rowH, y0: o.y0, ground: o.y0 + o.rows * o.rowH + (o.air != null ? o.air : 10) };
  G.X = k => padL + k * u;                       /* element position -> pixels */
  G.F = f => padL + f * (W - padL - padR);       /* fraction of the input -> pixels */
  G.top = p => o.y0 + (p - 1) * o.rowH;          /* upper edge of level p */
  G.mid = p => o.y0 + (p - 0.5) * o.rowH;        /* middle of level p: tips of the poles */
  return G;
}
function levelLines(G, o) {
  let h = "";
  const lit = (o && o.lit) || (() => false);
  for (let p = 1; p <= Math.ceil(G.rows - 1e-9); p++) {
    if (G.top(p) + G.rowH * 0.5 > G.ground) break;
    h += line(G.padL - 4, G.mid(p), G.W - G.padR, G.mid(p), { stroke: C.cyan, op: 0.13, dash: "2 5" }) +
         T(G.padL - 17, G.mid(p) + 4.5, p, { size: 13, weight: lit(p) ? 700 : 600, fill: lit(p) ? C.yellow : C.lime, op: lit(p) ? 1 : 0.8 });
  }
  return h + ((o && o.name) !== false ? T(4, G.y0 - 8, "level", { anchor: "start", size: 11, fill: C.lime, op: 0.8 }) : "");
}
/* all poles down to level `deep`; look(p, k) gives color, width and opacity (or null to leave one out) */
function poles(G, deep, look, grow) {
  let h = "";
  for (let p = deep; p >= 1; p--) {
    const gap = G.n / 2 ** p; if (gap * G.u < 2.2) continue;
    for (let k = 1; k < 2 ** p; k += 2) {
      const L = look(p, k * gap); if (!L) continue;
      const y = G.mid(p), t = grow ? grow(p) : 1;
      h += line(G.X(k * gap), G.ground, G.X(k * gap), G.ground + (y - G.ground) * t, { stroke: L.c, sw: L.w, cap: "round", op: L.op });
    }
  }
  return h;
}
const poleWidth = p => Math.max(1.6, 7.6 - 1.15 * p);
/* the half-open interval (a, b], drawn as on the front page of the website */
function rod(xa, xb, y, c, o) {
  const hh = Math.min((o && o.hh) || 7, Math.max(3, 0.62 * (xb - xa - 2))), u = hh / 12, sw = (o && o.sw) || 2;
  return `<g stroke="${c}" fill="none" stroke-linecap="round" stroke-linejoin="round" opacity="${op(o && o.op != null ? o.op : 1)}">` +
    `<line x1="${f1(xa + 4 * u)}" y1="${f1(y)}" x2="${f1(xb - 3 * u)}" y2="${f1(y)}" stroke-width="${f1(sw * 1.3)}"/>` +
    `<path d="M${f1(xa + 7.5 * u)},${f1(y - hh)} Q${f1(xa - 7.5 * u)},${f1(y)} ${f1(xa + 7.5 * u)},${f1(y + hh)}" stroke-width="${f1(sw)}"/>` +
    `<path d="M${f1(xb - 9 * u)},${f1(y - hh)} H${f1(xb)} V${f1(y + hh)} H${f1(xb - 9 * u)}" stroke-width="${f1(sw)}"/></g>`;
}
/* half a rod: it starts in the middle of a run (xm), covers this run up to xe, and goes on beyond it (dashed) */
function halfRod(xm, xe, xo, y, c, o) {
  const left = xe < xm, hh = 7, u = hh / 12, d = left ? -1 : 1;
  const end = left ? `M${f1(xm - 9 * u)},${f1(y - hh)} H${f1(xm - 1)} V${f1(y + hh)} H${f1(xm - 9 * u)}` : `M${f1(xm + 7.5 * u)},${f1(y - hh)} Q${f1(xm - 6 * u)},${f1(y)} ${f1(xm + 7.5 * u)},${f1(y + hh)}`;
  return `<g stroke="${c}" fill="none" stroke-linecap="round" stroke-linejoin="round"><path d="${end}" stroke-width="2.4"/>` + line(xm + 3 * d, y, xe, y, { stroke: c, sw: 3.1, cap: "round" }) + line(xe + 7 * d, y, xo, y, { stroke: c, sw: 2.6, dash: "2 7", cap: "round" }) + "</g>";
}
/* one slab from x0 to x1: the parts of the runs in their colors; ends = run ends in pixels */
function slab(x0, x1, y, h, ends, o) {
  let s = "";
  for (let i = 0; i + 1 < ends.length; i++) {
    const a = Math.max(x0, ends[i]), b = Math.min(x1, ends[i + 1]);
    if (b - a > 0.4) s += rect(a + 0.6, y, Math.max(0.6, b - a - 1.2), h, { fill: o.fill ? o.fill(i) : col(i), op: o.part ? o.part(i) : 1 });
  }
  return `<g opacity="${op(o.op != null ? o.op : 1)}">` + s + rect(x0 + 0.4, y - 0.8, x1 - x0 - 0.8, h + 1.6, { rx: 3.5, stroke: o.stroke || "rgba(234,242,255,.55)", sw: o.sw || 1.1, dash: o.dash }) + "</g>";
}
/* the box above a run: blue part lg(n/L) levels, green part two more */
function box(x, w, y0, blue, all, rowH, o) {
  const yb = y0 + blue * rowH, ye = y0 + all * rowH, c = (o && o.c) || C.lime, a = o && o.op != null ? o.op : 1;
  return `<g opacity="${op(a)}">` + rect(x + 0.5, y0, w - 1, yb - y0, { fill: C.blueFill }) + rect(x + 0.5, yb, w - 1, ye - yb, { fill: (o && o.fill) || C.greenFill }) +
    line(x + 0.5, y0, x + 0.5, ye, { stroke: c, sw: 1, op: 0.45 }) + line(x + w - 0.5, y0, x + w - 0.5, ye, { stroke: c, sw: 1, op: 0.45 }) +
    line(x + 1, ye, x + w - 1, ye, { stroke: c, sw: 2.6, cap: "round" }) + "</g>";
}
/* the runs on the ground, with handles between them */
function runBlocks(G, y, h, ends, Ls, o) {
  let s = "";
  Ls.forEach((L, i) => {
    const x = ends[i], w = ends[i + 1] - x, a = o && o.op ? o.op(i) : 1;
    s += rect(x + 0.6, y, w - 1.2, h, { rx: 3, fill: col(i), op: a }) + (w >= 8.5 * String(L).length + 3 ? T(x + w / 2, y + h / 2 + 4.6, L, { fill: C.dark, weight: 700, op: Math.max(a, 0.6) }) : "");
  });
  if (o && o.handles) for (let i = 1; i < Ls.length; i++) {
    const on = o.on === i, x = ends[i];
    s += rect(x - 3.2, y - 4, 6.4, h + 8, { rx: 3.2, fill: on ? C.yellow : C.ink, stroke: C.dark, sw: 1.4 });
  }
  return s;
}
