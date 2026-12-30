/* =====================================================================================
   The Lean proof on the page: hover cards, cross-links, proof states, and the example
   written as Lean values.  The code blocks themselves are generated from Lean's own
   semantic information (SubVerso); see tools/gen.py.
   ===================================================================================== */
const eh = s => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
const natLog2 = x => { let k = 0; while (x >= 2) { x = Math.floor(x / 2); k++; } return k; };

/* ---------- the example as Lean values (mirrors the Lean definitions; checked against #eval) ---------- */
function leanValues(m) {
  const { Ls, n, s, A, P, nodes, r } = m;
  const term = id => { const v = nodes[id]; return v.leaf ? "leaf " + (v.e - v.s) : "node " + v.P + " " + par(v.l) + " " + par(v.r); };
  const par = id => "(" + term(id) + ")";
  const pp = (id, ind, width) => {
    const v = nodes[id], flat = term(id);
    if (v.leaf || flat.length + ind <= width) return flat;
    const pad = " ".repeat(ind + 2);
    return "node " + v.P + "\n" + pad + "(" + pp(v.l, ind + 3, width) + ")\n" + pad + "(" + pp(v.r, ind + 3, width) + ")";
  };
  const stackStr = st => "[" + st.slice().reverse().map(e => "(" + term(e.t) + ", " + e.P + ")").join(", ") + "]";
  const list = xs => "[" + xs.join(", ") + "]";
  /* stateAfter Ls k, for k = 0 .. r-1 */
  const states = [];
  m.trace.forEach(t => { if (t.kind === "start" || t.kind === "push") states.push({ stack: t.stack, cur: t.cur, s: s[states.length], len: Ls[states.length] }); });
  const stateStr = σ => "{ stack := " + stackStr(σ.stack) + ", s := " + σ.s + ", len := " + σ.len + " }";
  /* the tree obtained by finishing now: finish σ.stack (leaf σ.len) */
  const finishStr = σ => { let t = "leaf " + σ.len; for (let i = σ.stack.length - 1; i >= 0; i--) t = "node " + σ.stack[i].P + " " + par(σ.stack[i].t) + " (" + t + ")"; return t; };
  const poles = (p, a) => Math.floor(a * 2 ** p / (2 * n));
  const box = L => natLog2(Math.floor(n / L)) + 2;
  const merges = nodes.map((v, id) => id).filter(id => !nodes[id].leaf);
  const firstMid = id => A[nodes[id].lo], lastMid = id => A[nodes[id].hi];
  const levels = i => m.anc[i].slice().reverse().map(id => nodes[id].P);             /* the slabs above run i, from the top */
  const colStr = i => "⟨" + Ls[i] + ", " + list(levels(i)) + "⟩";
  return { m, Ls, n, s, A, P, r, nodes, term, par, pp, stackStr, list, states, stateStr, finishStr, poles, box, merges, firstMid, lastMid, levels, colStr,
           area: Ls.reduce((t, L) => t + L * box(L), 0), T: "powersortTree Ls" };
}

const row = (lhs, rhs, note) => '<div class="exr"><span>' + eh(lhs) + '</span><span class="eq">=</span><b>' + eh(rhs) + "</b>" + (note ? '<i>' + note + "</i>" : "") + "</div>";
const fact = (txt, note) => '<div class="exr"><span>' + txt + "</span>" + (note ? "<i>" + note + "</i>" : "") + "</div>";
const pre = txt => '<pre class="exp">' + eh(txt) + "</pre>";
const ok = ' <span class="okk">&check;</span>';
const perBoundary = (V, f) => { let h = ""; for (let i = 1; i < V.r; i++) h += f(i, V.s[i - 1], V.Ls[i - 1], V.Ls[i], V.P[i]); return h || fact("A single run has no boundaries."); };
const perState = (V, f) => V.states.map((σ, k) => f(σ, k)).join("");
const topLevel = σ => σ.stack.length ? σ.stack[σ.stack.length - 1].P : 0;
const colTable = V => "[" + V.Ls.map((_, i) => V.colStr(i)).join(",\n   ") + "]";

const EXF = {
  "@lean-tree": V => fact("The run lengths of the pictures as a Lean list, and their sum:") + row("Ls", V.list(V.Ls)) + row("n = Ls.sum", V.n),
  "MergeTree": V => fact("The picture at the top of the page, as a value (how Powersort computes it: with the stack, further down):") + pre("powersortTree Ls =\n  " + V.pp(V.m.root, 2, 62)),
  "MergeTree.size": V => row("(" + V.T + ").size", V.n) + V.merges.slice(0, 3).map(id => row("(" + V.term(id) + ").size", V.nodes[id].e - V.nodes[id].s)).join(""),
  "MergeTree.leaves": V => row("(" + V.T + ").leaves", V.list(V.Ls)),
  "MergeTree.mergeCost": V => row("(" + V.T + ").mergeCost", V.m.M, V.merges.length ? "the widths of all slabs: " + V.merges.map(id => V.nodes[id].e - V.nodes[id].s).join(" + ") : ""),
  "MergeTree.columns": V => fact("The slabs above every run, from the top: their levels.") + pre("(" + V.T + ").columns =\n  " + colTable(V)),
  "MergeTree.mergeCost_eq": V => fact(eh("run length times number of slabs, added up:  " + V.Ls.map((L, i) => L + "·" + V.m.depth[i]).join(" + ") + " = " + V.m.M) + ok),
  "MergeTree.sum_leaves": V => fact(eh(V.Ls.join(" + ") + " = " + V.n) + ok),

  "box": V => V.Ls.map(L => row("box " + V.n + " " + L, V.box(L), "lg(" + V.n + "/" + L + ") + 2 = " + (Math.log2(V.n / L) + 2).toFixed(2))).join(""),
  "powersortTree_mergeCost": V => row("(" + V.T + ").mergeCost", V.m.M) +
    row("(Ls.map fun L => L * box Ls.sum L).sum", V.area, eh(V.Ls.map(L => L + "·" + V.box(L)).join(" + "))) + fact(V.m.M + " ≤ " + V.area + ok),
  "entropy": V => fact(eh("entropy Ls ≈ " + (V.m.nH / V.n).toFixed(3)), "a real number; Lean proves facts about it but does not compute it"),
  "powersortTree_mergeCost_entropy": V => fact(V.m.M + " ≤ " + V.n + " · (" + (V.m.nH / V.n).toFixed(3) + " + 2) ≈ " + (V.m.nH + 2 * V.n).toFixed(1) + ok),
  "powersortTree_leaves": V => row("(" + V.T + ").leaves", V.list(V.Ls), "the runs, unchanged and in order"),

  "mid": V => V.Ls.map((L, i) => row("mid " + V.s[i] + " " + L, V.A[i], "run " + (i + 1) + ": its middle is at " + V.A[i] / 2)).join(""),
  "poles": V => {
    const maxP = Math.max(1, ...V.P);
    let h = '<div class="ext"><table><tr><th>middle <code>a</code></th>' + V.A.map(a => "<th>" + a + "</th>").join("") + "</tr>";
    for (let p = 0; p <= maxP; p++) h += "<tr><th><code>poles " + V.n + " " + p + " a</code></th>" + V.A.map((a, i) => { const c = V.poles(p, a), first = i > 0 && V.P[i] === p; return "<td" + (first ? ' class="first"' : "") + ">" + c + "</td>"; }).join("") + "</tr>";
    return h + "</table></div>" + fact("One column per run, one row per level. A marked number is the first in its column to differ from its left neighbor: on this level the rod between the two runs meets its first pole.");
  },
  "power": V => perBoundary(V, (i, s, L, L2, P) => row("power " + V.n + " " + V.A[i - 1] + " " + V.A[i], P, "rod " + i)),
  "powerFrom": V => V.r < 2 ? "" : fact("The first rod drops, <code>" + eh("powerFrom " + V.n + " " + V.A[0] + " " + V.A[1] + " " + V.n + " 0") + "</code>:") +
    Array.from({ length: V.P[1] + 1 }, (_, p) => fact(eh("level " + p + ":  poles = " + V.poles(p, V.A[0]) + " and " + V.poles(p, V.A[1])), V.poles(p, V.A[0]) < V.poles(p, V.A[1]) ? "different: a pole stands in the way; return " + p : "equal: no pole in the way, drop on")).join(""),
  "boundaryPower": V => perBoundary(V, (i, s, L, L2, P) => row("boundaryPower " + V.n + " " + s + " " + L + " " + L2, P, "rod " + i)),
  "boundaryPower_le": V => perBoundary(V, (i, s, L, L2, P) => fact(eh("rod " + i + ":  " + P + " ≤ box " + V.n + " " + L + " = " + V.box(L) + "  ∧  " + P + " ≤ box " + V.n + " " + L2 + " = " + V.box(L2)) + ok)),

  "HeapAt": V => fact("<code>HeapAt " + V.n + " (powersortTree Ls) 0</code> holds. Every merge is on the level of its power:") +
    V.merges.map(id => { const v = V.nodes[id]; return fact(eh(v.P + " = power " + V.n + " " + V.lastMid(v.l) + " " + V.firstMid(v.r)) + ok, "the slab of width " + (v.e - v.s) + " that starts at " + v.s); }).join(""),
  "MergeTree.Below": V => { const v = V.nodes[V.m.root]; return v.leaf ? fact("A single run: nothing is required.") : fact(eh("(powersortTree Ls).Below 0  means  0 < " + v.P) + ok); },
  "MergeTree.firstMid": V => row("(" + V.T + ").firstMid 0", V.A[0]),
  "MergeTree.lastMid": V => row("(" + V.T + ").lastMid 0", V.A[V.r - 1]),
  "Heap": V => fact("<code>Heap " + V.n + " (powersortTree Ls)</code> holds: the picture above is a power heap." + ok),
  "powersortTree_columns": V => V.Ls.map((L, i) => { const l = V.levels(i); return fact(eh("run " + (i + 1) + " (length " + L + "):  " + (l.length ? l.join(" < ") + " ≤ box " + V.n + " " + L + " = " + V.box(L) : "no slabs")) + ok); }).join(""),
  "powersortTree_merges": V => V.Ls.map((L, i) => fact(eh("run " + (i + 1) + " (length " + L + "):  " + V.m.depth[i] + " ≤ " + V.box(L)) + ok)).join(""),

  "Stack": V => { const σ = V.states.reduce((a, b) => b.stack.length > a.stack.length ? b : a); return fact("The moment with the most waiting runs, lowest level first:") + pre(V.stackStr(σ.stack) + " : Stack"); },
  "init": V => row("init " + V.Ls[0], V.stateStr(V.states[0])),
  "collapse": V => V.r < 2 ? "" : fact("The calls made while reading the runs:") + V.states.slice(1).map((σ, k) => {
    const before = V.states[k], rest = σ.stack.slice(0, -1), top = σ.stack[σ.stack.length - 1];
    return pre("collapse " + top.P + " " + V.stackStr(before.stack) + " (leaf " + before.len + ")\n  = (" + V.stackStr(rest) + ", " + V.term(top.t) + ")"); }).join(""),
  "step": V => V.r < 2 ? "" : V.states.slice(1).map((σ, k) => { const b = V.states[k];
    return fact(eh("run " + (k + 2) + ":  P := boundaryPower " + V.n + " " + b.s + " " + b.len + " " + σ.len + " = " + σ.stack[σ.stack.length - 1].P), "merge what waits below level P, then wait there"); }).join(""),
  "State.tree": V => perState(V, (σ, k) => pre("(stateAfter Ls " + k + ").tree = " + V.finishStr(σ))),
  "powersortTree": V => pre("powersortTree " + V.list(V.Ls) + " =\n  " + V.pp(V.m.root, 2, 62)),
  "stateAfter": V => perState(V, (σ, k) => pre("stateAfter Ls " + k + " = " + V.stateStr(σ))),
  "stackSize": V => perState(V, (σ, k) => row("stackSize (stateAfter Ls " + k + ").stack", σ.s)),
  "topLevel": V => perState(V, (σ, k) => row("topLevel (stateAfter Ls " + k + ").stack", topLevel(σ))),
  "Inv": V => perState(V, (σ, k) => fact(eh("after " + (k + 1) + " run" + (k ? "s" : "") + ":  heap") + ok + eh("   start: " + σ.s + " = " + σ.s) + ok + eh("   le_n: " + σ.s + " + " + σ.len + " ≤ " + V.n) + ok)),
  "stack_levels": V => perState(V, (σ, k) => fact(eh("after " + (k + 1) + " run" + (k ? "s" : "") + ", waiting on levels " + V.list(σ.stack.slice().reverse().map(e => e.P)) + ", all between 1 and " + (natLog2(V.n) + 1)) + ok)),
  "stack_height": V => perState(V, (σ, k) => fact(eh("(stateAfter Ls " + k + ").stack.length = " + σ.stack.length + " ≤ Nat.log2 " + V.n + " + 1 = " + (natLog2(V.n) + 1)) + ok)),

  "powerloop": V => perBoundary(V, (i, s, L, L2, P) => row("powerloop " + s + " " + L + " " + L2 + " " + V.n, P, "rod " + i)),
  "powerloop_eq_power": V => perBoundary(V, (i, s, L, L2, P) => fact(eh("powerloop " + s + " " + L + " " + L2 + " " + V.n + " = " + P + " = boundaryPower " + V.n + " " + s + " " + L + " " + L2) + ok)),
  "runs": V => { const X = sortExample(V); return X ? fact("A list with these run lengths (run <i>i</i> starts below the end of run <i>i</i>&minus;1):") + pre("xs = " + V.list(X.xs)) + pre("runs (· ≤ ·) xs =\n  [" + X.runs.map(V.list).join(",\n   ") + "]") + row("(runs (· ≤ ·) xs).map List.length", V.list(V.Ls)) : ""; },
  "powersort": V => { const X = sortExample(V); return X ? pre("powersort (· ≤ ·) xs =\n  " + V.list(X.xs.slice().sort((a, b) => a - b))) : ""; },
};
function sortExample(V) {
  if (V.n > 48) return null;
  const runs = V.Ls.map((L, i) => Array.from({ length: L }, (_, j) => V.r - i + j));
  return { runs, xs: [].concat(...runs) };
}

/* the stack figure's current step, as a Lean expression */
function leanStepHtml(V, k) {
  const m = V.m, t = m.trace[k], N = m.trace.length - 1;
  const cur = V.term(t.cur), st = V.stackStr(t.stack);
  let h = '<div class="ex-l">the step shown in the picture above (step ' + k + " / " + N + "), in Lean</div>";
  if (t.kind === "start") h += pre("stateAfter Ls 0 = init " + V.Ls[0] + "\n  = " + V.stateStr(V.states[0]));
  else if (t.kind === "power") { const b = V.states[t.i - 1];
    h += pre("step " + V.n + " σ " + V.Ls[t.i] + "      -- σ = stateAfter Ls " + (t.i - 1) + ", the new run has length " + V.Ls[t.i] + "\n  P := boundaryPower " + V.n + " " + b.s + " " + b.len + " " + V.Ls[t.i] + " = " + t.p +
      "\n  r := collapse " + t.p + " " + st + " (" + cur + ")"); }
  else if (t.kind === "merge") h += pre("collapse " + t.p + " " + st + " (" + cur + ")      -- one merge = one call of collapse");
  else if (t.kind === "push") h += pre("stateAfter Ls " + t.i + "\n  = " + V.stateStr(V.states[t.i]));
  else if (t.kind === "final") h += pre("finish " + st + " (" + cur + ")      -- no runs left; one merge = one call of finish");
  else h += pre("powersortTree Ls =\n  " + V.pp(m.root, 2, 62));
  return h;
}

/* ---------- filling the example boxes ---------- */
const LEAN = { V: null, tip: null, pinned: false, anchor: null, back: null };
function leanExamples() {
  LEAN.V = leanValues(ST.m);
  document.querySelectorAll(".ex[data-ex]").forEach(el => {
    const f = EXF[el.dataset.ex]; if (!f) return;
    const h = f(LEAN.V); el.hidden = !h;
    el.innerHTML = h ? (el.classList.contains("ex-g") ? "" : '<div class="ex-l">with the example runs ' + eh(ST.runs.join(" ")) + "</div>") + h : "";
  });
  leanStep();
}
function leanStep() {
  const el = document.getElementById("leanLive"); if (!el || !LEAN.V) return;
  el.innerHTML = leanStepHtml(LEAN.V, clamp(F6.k, 0, ST.m.trace.length - 1));
}

/* ---------- hover cards ---------- */
const md = t => eh(t).replace(/`([^`]+)`/g, "<code>$1</code>").replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>");
/* the page's example for the names that mean the same thing everywhere in the development */
function exampleOf(name, type) {
  if (!LEAN.V) return "";
  if ((name === "Ls" || name === "runs") && /^List (Nat|ℕ)$/.test(type)) return "[" + ST.runs.join(", ") + "]";
  if (name === "n" && /^(Nat|ℕ)$/.test(type)) return String(LEAN.V.n);
  return "";
}
function goalsHtml(g) {
  const G = LX.G[g];
  if (!G.length) return '<div class="tt-st"><div class="tt-l">after this step</div>nothing is left to show here.</div>';
  return '<div class="tt-st"><div class="tt-l">left to show after this step' + (G.length > 1 ? " (" + G.length + " cases)" : "") + "</div>" + G.map(([name, hyps, concl]) =>
    (name ? '<div class="tt-case">case ' + eh(name) + "</div>" : "") + '<pre class="lcode">' + hyps.map(i => '<span class="zh">' + eh(LX.S[i]) + "</span>\n").join("") + "<b>⊢ " + eh(LX.S[concl]) + "</b></pre>").join("") + "</div>";
}
function tipHtml(t) {
  if (t.matches("a.zo")) {
    const card = document.getElementById(decodeURIComponent(t.getAttribute("href").slice(1))); if (!card) return "";
    const g = card.querySelector(".ld-g"), s = card.querySelector(".ls"), ex = card.querySelector(":scope > .ex");
    return '<div class="tt-l">' + card.querySelector(".ld-k").textContent + " " + eh(card.querySelector(".ld-n").textContent) + "</div>" + (g ? "<p>" + g.innerHTML + "</p>" : "") +
      '<pre class="lcode">' + s.innerHTML + "</pre>" + (ex && !ex.hidden ? '<div class="ex tt-exbox">' + ex.innerHTML + "</div>" : "") +
      '<div class="tt-f">click to go there &middot; the browser&rsquo;s back button returns</div>';
  }
  if (t.dataset.x != null) { const [name, sig, doc] = LX.X[t.dataset.x];
    return '<div class="tt-l">from Lean&rsquo;s library</div><pre class="lcode">' + eh(sig) + "</pre>" + (doc ? "<p>" + md(doc) + "</p>" : ""); }
  if (t.classList.contains("zv")) { const ex = exampleOf(t.textContent, LX.Y[t.dataset.y]);
    return '<div class="tt-l">a name introduced in this statement or proof</div><pre class="lcode">' + eh(t.textContent + " : " + LX.Y[t.dataset.y]) + "</pre>" +
      (ex ? '<div class="tt-ex">in the example: <b>' + eh(ex) + "</b></div>" : ""); }
  let h = "";
  if (t.dataset.d != null) h += '<div class="tt-l">Lean keyword <code>' + eh(t.textContent) + "</code></div><p>" + md(LX.K[t.dataset.d]) + "</p>";
  const tac = t.closest(".zt"); if (tac && t.classList.contains("zk")) h += goalsHtml(tac.dataset.g);
  return h;
}
function tipShow(t, pin) {
  const h = tipHtml(t); if (!h) return;
  const tip = LEAN.tip; tip.style.maxHeight = ""; tip.innerHTML = h; tip.hidden = false; tip.classList.toggle("pinned", !!pin); LEAN.pinned = !!pin; LEAN.anchor = t;
  const r = t.getBoundingClientRect(), w = Math.min(560, window.innerWidth - 24); tip.style.maxWidth = w + "px";
  const left = clamp(r.left, 12, Math.max(12, window.innerWidth - tip.offsetWidth - 12));
  const roomBelow = window.innerHeight - r.bottom - 14, roomAbove = r.top - 14;
  const below = tip.offsetHeight <= roomBelow || roomBelow >= roomAbove;
  tip.style.maxHeight = Math.max(120, below ? roomBelow : roomAbove) + "px";
  tip.style.left = left + window.scrollX + "px";
  tip.style.top = (below ? r.bottom + 6 : r.top - tip.offsetHeight - 6) + window.scrollY + "px";
  document.querySelectorAll(".zvh").forEach(e => e.classList.remove("zvh"));
  if (t.classList.contains("zv")) { const card = t.closest(".ld"); if (card) card.querySelectorAll('.zv[data-v="' + t.dataset.v + '"]').forEach(e => e.classList.add("zvh")); }
}
function tipHide() { LEAN.tip.hidden = true; LEAN.pinned = false; LEAN.anchor = null; document.querySelectorAll(".zvh").forEach(e => e.classList.remove("zvh")); }
const TIP_SEL = "a.zo, .lcode [data-x], .lcode .zv, .lcode [data-d], .lcode .zt .zk";

/* ---------- cross-links: open the folded boxes around the target and go there ---------- */
function leanGo(id, push, now) {
  const el = document.getElementById(id); if (!el) return false;
  for (let p = el; p; p = p.parentElement) if (p.tagName === "DETAILS") p.open = true;
  if (push) { try { history.pushState(null, "", "#" + encodeURIComponent(id)); } catch (_) {} LEAN.back.hidden = false; }
  el.scrollIntoView({ behavior: now ? "instant" : "smooth", block: el.classList.contains("ld") ? "center" : "start" });
  if (el.matches(".ld, .lx")) { el.classList.remove("flash"); void el.offsetWidth; el.classList.add("flash"); }
  return true;
}
const leanHashId = () => { const h = decodeURIComponent(location.hash.slice(1)); return /^(L-|lean-)/.test(h) ? h : ""; };

function leanInit() {
  /* the numbers in the overview */
  const st = LX.stats, core = ["Power", "Tree", "Policy", "Invariant", "Main"].reduce((t, f) => t + st.lines[f], 0);
  const sn = document.getElementById("leanStats");
  if (sn) sn.innerHTML = "<b>" + st.decls + "</b> declarations (" + st.defs + " definitions, " + st.thms + " theorems). The two guarantees take <b>" + core +
    "</b> lines of Lean, without comments; sorting adds " + st.lines.Sort + ", CPython&rsquo;s loop " + st.lines.Powerloop + ", the entropy form " + st.lines.Entropy + ".";
  const tip = LEAN.tip = document.createElement("div"); tip.className = "ltip"; tip.setAttribute("role", "tooltip"); tip.hidden = true; document.body.append(tip);
  const back = LEAN.back = document.createElement("button"); back.className = "btn lback"; back.innerHTML = "&larr; back"; back.hidden = true; back.title = "Back to where you were";
  back.onclick = () => history.back(); document.body.append(back);
  document.addEventListener("mouseover", e => { if (LEAN.pinned) return; const t = e.target.closest && e.target.closest(TIP_SEL); if (t) tipShow(t, false); });
  document.addEventListener("mouseout", e => { if (LEAN.pinned) return; const t = e.target.closest && e.target.closest(TIP_SEL); if (t && !(e.relatedTarget && t.contains(e.relatedTarget))) tipHide(); });
  document.addEventListener("focusin", e => { const t = e.target.closest && e.target.closest("a.zo"); if (t && !LEAN.pinned) tipShow(t, false); });
  document.addEventListener("focusout", e => { if (!LEAN.pinned) tipHide(); });
  document.addEventListener("click", e => {
    const a = e.target.closest && e.target.closest('a[href^="#L-"], a[href^="#lean-"]');
    if (a) { e.preventDefault(); tipHide(); leanGo(decodeURIComponent(a.getAttribute("href").slice(1)), true); return; }
    if (LEAN.tip.contains(e.target)) return;
    const t = e.target.closest && e.target.closest(TIP_SEL);
    if (t && !(LEAN.pinned && LEAN.anchor === t)) tipShow(t, true); else if (!LEAN.tip.hidden) tipHide();
  });
  document.addEventListener("keydown", e => { if (e.key === "Escape") tipHide(); });
  window.addEventListener("hashchange", () => { const id = leanHashId(); if (id) leanGo(id, false); });
  window.addEventListener("popstate", () => { if (!leanHashId()) LEAN.back.hidden = true; });
  document.querySelectorAll(".lx-body").forEach(b => {
    const btn = document.createElement("button"); btn.className = "btn lx-all"; btn.textContent = "unfold all proofs in this panel";
    btn.onclick = () => { const all = [...b.querySelectorAll("details:not(.lum)")], open = all.some(d => !d.open);
      all.forEach(d => d.open = open); btn.textContent = (open ? "fold" : "unfold") + " all proofs in this panel"; };
    if (b.querySelector("details")) b.querySelector(".lx-i").after(btn);
  });
}
