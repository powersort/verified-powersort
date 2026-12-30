/* ---------- the model: everything derived from the run lengths ---------- */
function psModel(Ls) {
  const r = Ls.length, n = Ls.reduce((a, b) => a + b, 0);
  const s = []; { let t = 0; for (const L of Ls) { s.push(t); t += L; } }
  const A = Ls.map((L, i) => 2 * s[i] + L);                 /* doubled midpoints: integers */
  const cell = (p, a) => Math.floor(a * 2 ** p / (2 * n));
  /* P[i]: power of the boundary between run i-1 and run i (1 <= i < r); P[0] = P[r] = 0 */
  const P = new Array(r + 1).fill(0);
  for (let i = 1; i < r; i++) { let p = 1; while (cell(p, A[i - 1]) === cell(p, A[i])) p++; P[i] = p; }
  /* the stack algorithm, recorded step by step */
  const nodes = [];
  const leaf = i => (nodes.push({ leaf: true, lo: i, hi: i, s: s[i], e: s[i] + Ls[i], parent: -1 }), nodes.length - 1);
  const merge = (x, y, b) => {
    nodes.push({ leaf: false, P: P[b], b, l: x, r: y, lo: nodes[x].lo, hi: nodes[y].hi, s: nodes[x].s, e: nodes[y].e, parent: -1 });
    const id = nodes.length - 1; nodes[x].parent = id; nodes[y].parent = id; return id;
  };
  const trace = []; let stack = [], cur = leaf(0), maxStack = 0;
  const snap = (kind, o) => trace.push(Object.assign({ kind, stack: stack.map(e => ({ t: e.t, P: e.P, b: e.b })), cur, read: nodes[cur].hi }, o || {}));
  snap("start");
  for (let i = 1; i < r; i++) {
    const p = P[i];
    snap("power", { i, p });
    while (stack.length && stack[stack.length - 1].P > p) {
      const top = stack.pop(); cur = merge(top.t, cur, top.b); snap("merge", { i, p, popped: top.P });
    }
    stack.push({ t: cur, P: p, b: i }); maxStack = Math.max(maxStack, stack.length);
    cur = leaf(i); snap("push", { i, p });
  }
  while (stack.length) { const top = stack.pop(); cur = merge(top.t, cur, top.b); snap("final", { popped: top.P }); }
  snap("done");
  const root = cur;
  /* depths, ancestors */
  const leafId = []; nodes.forEach((v, id) => { if (v.leaf) leafId[v.lo] = id; });
  const anc = Ls.map((_, i) => { const out = []; let v = nodes[leafId[i]]; while (v.parent >= 0) { out.push(v.parent); v = nodes[v.parent]; } return out; });
  const depth = anc.map(a => a.length);
  nodes.forEach((v, id) => { let d = 0, w = v; while (w.parent >= 0) { d++; w = nodes[w.parent]; } v.depth = d; });
  const M = Ls.reduce((t, L, i) => t + L * depth[i], 0);
  const lg = Ls.map(L => Math.log2(n / L));
  const dBound = Ls.map(L => { let d = 1; while (L * 2 ** d < 2 * n) d++; return d; });   /* ceil(lg(n/L)) + 1 */
  const nH = Ls.reduce((t, L, i) => t + L * lg[i], 0);
  return { Ls, r, n, s, A, P, nodes, root, trace, maxStack, leafId, anc, depth, M, lg, dBound, nH,
           stackBound: Math.floor(Math.log2(n)) + 1, maxP: Math.max(1, ...P) };
}
function parseRuns(txt) {
  const t = String(txt).replace(/^\s*@?runs\b[:=]?/i, "").trim();
  const xs = t.split(/[\s,;]+/).filter(Boolean).map(Number);
  if (!xs.length) return { err: "Please enter at least one run length." };
  if (xs.some(x => !Number.isInteger(x) || x < 1)) return { err: "Run lengths are positive whole numbers, e.g. 5 3 3 14 1 2." };
  if (xs.length > 40) return { err: "At most 40 runs, please." };
  if (xs.reduce((a, b) => a + b, 0) > 2000) return { err: "At most 2000 elements in total, please." };
  return { runs: xs };
}
if (typeof module !== "undefined") module.exports = { psModel, parseRuns };
