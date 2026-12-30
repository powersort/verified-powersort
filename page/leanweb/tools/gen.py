#!/usr/bin/env python3
"""Render the Lean development for the explainer page.

Input : SubVerso module exports (json/*.json), i.e. Lean's own semantic information.
Output: ../../generated/lean-panels.json  placeholder -> HTML (fold-out panels with one card per declaration)
        ../../generated/lean-hover.js     hover data: library constants, variable types, proof states
Every declaration of the project is placed in exactly one panel (checked)."""
import json, os, re, sys, html
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lw import Mod, MODS, FILES, decls, kind, short, tk_text

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, '..', '..', 'generated')
PROJECT = os.path.join(HERE, '..', '..', '..')                   # the Lean project
esc = lambda s: html.escape(s, quote=False)
att = lambda s: html.escape(s, quote=True)

# ---------------------------------------------------------------- layout: where each declaration goes
# (id, pictogram, title, intro, main declarations, supporting declarations, label for the supporting ones)
GROUPS = [
 ('lean-tree', 'pi-tree', 'the picture as a Lean value',
  'A merge tree is a nested term: <code>leaf L</code> is a run of length <i>L</i>, and <code>node P l r</code> is one slab: it merges the parts <code>l</code> and <code>r</code>, on level <code>P</code>. The <code>columns</code> are the picture read run by run: the slabs above every run.',
  ['MergeTree', 'MergeTree.size', 'MergeTree.mergeCost', 'MergeTree.Column', 'MergeTree.columns', 'MergeTree.mergeCost_eq'],
  ['MergeTree.leaves', 'MergeTree.sum_leaves', 'MergeTree.columns_len', 'MergeTree.area_eq'], 'small facts about trees'),
 ('lean-cost', 'pi-fit', 'Guarantee 1',
  'Guarantee 1 in two forms. The first uses whole numbers only: the merge cost is at most the area of the boxes, with lg rounded down. The second states it with the entropy <i>H</i>; it follows by a short calculation with real numbers.',
  ['box', 'powersortTree_mergeCost', 'entropy', 'powersortTree_mergeCost_entropy', 'powersortTree_leaves'],
  ['sum_map_le', 'natLog2_le_logb', 'sum_split'], 'steps of the calculation'),
 ('lean-poles', 'pi-rod', 'poles, rods and powers',
  'Lean only counts: how many of the poles that reach level <code>p</code> stand to the left of a point? Between two points stands such a pole exactly if their counts differ. Positions are doubled, so that the middle of a run is a whole number.',
  ['mid', 'poles', 'power', 'powerFrom', 'boundaryPower'],
  ['pole_at_power', 'no_pole_above_power', 'power_le_of_pole', 'power_pos', 'poles_mono', 'poles_zero', 'powerFrom_spec', 'pole_at_n'],
  'basic facts about poles and rods'),
 ('lean-heap', 'pi-heap', 'low levels are merged last',
  'This becomes a property of the merge tree: every merge is on the level of its power, and the merges inside it are on lower levels. Such a tree is called a <b>power heap</b>. That Powersort builds one is shown further down, with the stack.',
  ['HeapAt', 'MergeTree.Below', 'MergeTree.firstMid', 'MergeTree.lastMid', 'Heap', 'powersortTree_spec'],
  ['HeapAt.lt_firstMid', 'HeapAt.lastMid_lt', 'HeapAt.gap', 'MergeTree.Below.mono'], 'small facts about power heaps'),
 ('lean-a', 'pi-sight', 'no two equal poles without a taller one between them',
  'Of the poles that reach a level, every second one also reaches the level above it. So two neighbors among them are never equally tall, and two rods cannot land on one level unless a taller pole stands between them.',
  ['poles_half', 'no_tie', 'one_per_level'], [], ''),
 ('lean-b', 'pi-slide', 'both rods of a run land inside its box',
  'The sliding run in three statements. A long rod always covers a pole. Half a run is long enough for the bottom level of its box. So both rods of a run land inside its box.',
  ['pole_of_long', 'power_le_of_long', 'boundaryPower_le'], [], ''),
 ('lean-fit', 'pi-climb', 'every slab stays in its box',
  'Now for all runs of the merge tree at once, by going down the tree: every part of a merge is either a merge on a lower level (a) or a run whose box contains this level (b).',
  ['Under', 'HeapAt.parts_under', 'HeapAt.column', 'powersortTree_columns', 'powersortTree_merges'], [], ''),
 ('lean-rule', 'pi-wait', 'the merge rule',
  'The pseudocode as a Lean program of three small functions. A merged run is kept as its merge tree, so the result of the program is the merge tree of the whole input.',
  ['Stack', 'State', 'init', 'collapse', 'step', 'finish', 'State.tree', 'powersortTree', 'stateAfter'], [], ''),
 ('lean-inv', 'pi-now', 'why the rule merges low levels last',
  'One sentence carries the proof: <b>if Powersort stopped reading now and finished all waiting merges, the result would be a power heap</b>, with low levels merged last. This is true at the start, and it stays true for every new run, because the level where the run in hand has to wait is free.',
  ['Inv', 'inv_init', 'finish_collapse', 'level_free', 'inv_step', 'inv_foldl', 'inv_stateAfter'],
  ['stackSize', 'topLevel', 'HeapAt.no_pole', 'collapse_levels', 'Heap.in_hand', 'Heap.replace', 'size_finish', 'lastMid_finish', 'leaves_finish', 'step_leaves'],
  'bookkeeping for the stack'),
 ('lean-stack', 'pi-one', 'Guarantee 2',
  'At most one run waits per level, and there are only lg <i>n</i> + 1 levels. So there cannot be more waiting runs than that.',
  ['stack_levels', 'stack_height', 'power_le_log'], ['Heap.levels', 'long_of_gap'], 'the two halves of the argument'),
 ('lean-sort', 'pi-sort', 'it really sorts',
  'The merge rule only sees run lengths. This part adds the elements: find the runs, ask the rule for a merge tree, carry out the merges. The result is the same list as Lean&rsquo;s own verified stable merge sort returns.',
  ['runs', 'MergeTree.mergeAlong', 'powersort', 'powersort_eq_mergeSort', 'pairwise_powersort', 'powersort_perm', 'sublist_powersort'],
  ['flatten_runs', 'ne_nil_of_mem_runs', 'pairwise_of_mem_runs', 'mergeSort_zipIdx_from', 'merge_mergeSort', 'mergeAlong_eq_mergeSort'], 'lemmas about runs and merging'),
 ('lean-cpython', 'pi-bits', 'the power as CPython computes it',
  'CPython finds the level without looking for poles: it writes both middles as binary fractions, bit by bit, and stops at the first bit where they differ. This loop returns exactly the power defined above.',
  ['powerloopAux', 'powerloop', 'powerloop_eq_power'], ['poles_eq_of_rem', 'next_bit', 'powerloopAux_eq'], 'the loop invariant'),
]

# ---------------------------------------------------------------- load
mods = {m: Mod(m) for m in MODS}
D = []
for m in MODS: D += decls(mods[m])
BY = {d['name']: d for d in D}
assert len(BY) == len(D), 'duplicate short names'
placed = [n for g in GROUPS for n in g[4] + g[5]]
assert sorted(placed) == sorted(BY), ('placement mismatch', set(placed) ^ set(BY))

# every name defined by a declaration (constructors, fields, ...) leads to its card
OWN = {}
for d in D:
    OWN[d['name']] = d['name']
    for x in d['defines']:
        OWN[short([int(p) if p.isdigit() else p for p in x.split('.')])] = d['name']
def own(name):
    s = short(name)
    while s:
        if s in OWN: return OWN[s]
        if '.' not in s: return None
        s = s.rsplit('.', 1)[0]
    return None

# ---------------------------------------------------------------- hover tables
class Table:
    def __init__(self): self.idx, self.rows = {}, []
    def add(self, key, row=None):
        if key not in self.idx: self.idx[key] = len(self.rows); self.rows.append(key if row is None else row)
        return self.idx[key]
X, Y, K, S, GS = Table(), Table(), Table(), Table(), Table()   # library constants, types, keyword docs, strings, goal sets

def para(doc, limit=300):
    if not doc: return ''
    p = re.sub(r'\s+', ' ', doc.strip().split('\n\n')[0]).strip()
    return p if len(p) <= limit else p[:limit].rsplit(' ', 1)[0] + ' …'
TRIVIAL_OPS = set('+ - * / < ≤ = ≠ > ≥ ^ ∧ ∨ → ↔ ¬ . , : := => | ( ) [ ] { }'.split())

def goals_id(mod, gids):
    if not gids: return GS.add(('done',), [])
    rows = []
    for g in gids:
        G = mod.goals[str(g)]
        hyps = []
        for h in G['hypotheses']:
            names = ' '.join(mod.toks[str(t)]['content'] for t in h['names'])
            hyps.append(S.add(names + ' : ' + re.sub(r'\s+', ' ', mod.text(h['typeAndVal'])).removeprefix(': ')))
        rows.append([G['name'] or '', hyps, S.add(re.sub(r'\s+', ' ', mod.text(G['conclusion'])))])
    return GS.add(json.dumps(rows), rows)

def render(mod, fl, uses, varids):
    out, cur = [], ()
    for k, payload, tac in fl:
        i = 0
        while i < len(cur) and i < len(tac) and cur[i] == tac[i]: i += 1
        out.append('</span>' * (len(cur) - i))
        for t in tac[i:]: out.append(f'<span class="zt" data-g="{goals_id(mod, t[1])}">')
        cur = tac
        if k == 'text': out.append(esc(payload)); continue
        c = esc(payload['content']); tk, v = kind(payload)
        if tk == 'const' or tk == 'anonCtor':
            o = own(v['name'])
            if tk == 'const' and v.get('isDef'): out.append(f'<b class="zd">{c}</b>')
            elif o:
                uses.add(o)
                out.append(f'<a class="zo{" za" if tk == "anonCtor" else ""}" href="#L-{att(o)}">{c}</a>')
            else:
                x = X.add(short(v['name']), [short(v['name']), v['signature'], para(v.get('docs'))])
                out.append(f'<span class="{"za" if tk == "anonCtor" else "zx"}" data-x="{x}">{c}</span>')
        elif tk == 'var':
            n = varids.setdefault(v['name'], len(varids))
            out.append(f'<span class="zv" data-v="{n}" data-y="{Y.add(v["type"])}">{c}</span>')
        elif tk == 'keyword':
            d = para(v.get('docs'), 260)
            out.append(f'<span class="zk" data-d="{K.add(d)}">{c}</span>' if d else f'<span class="zk">{c}</span>')
        elif tk == 'operator':
            d = para(v.get('docs'), 260)
            out.append(f'<span data-d="{K.add(d)}">{c}</span>' if d and payload['content'] not in TRIVIAL_OPS else c)
        elif tk in ('num', 'str', 'char'): out.append(f'<span class="zn">{c}</span>')
        elif tk in ('lineComment', 'blockComment', 'commentDelim', 'docComment'): out.append(f'<span class="zc">{c}</span>')
        elif tk == 'sort': out.append(f'<span class="zk">{c}</span>')
        else: out.append(c)
    out.append('</span>' * len(cur))
    return ''.join(out)

def strip_ws(fl, lead=True):
    fl = list(fl)
    while fl and fl[-1][0] == 'text' and not fl[-1][1].strip(): fl.pop()
    if lead and fl and fl[0][0] == 'text':
        t = fl[0][1]
        if '\n' in t: t = t[t.rfind('\n') + 1:]       # keep the indentation of the first line
        elif not t.strip(): t = ''
        fl[0] = ('text', t, fl[0][2])
        if not t: fl.pop(0)
    return fl

def gloss(doc):
    if not doc: return ''
    t = re.sub(r'\s+', ' ', doc.strip().removeprefix('/--').removesuffix('-/').strip())
    def code(m):
        c = m.group(1)
        return f'<a class="zo" href="#L-{att(c)}">{esc(c)}</a>' if c in BY else f'<code>{esc(c)}</code>'
    codes = []
    def keep(m): codes.append(code(m)); return f'\x00{len(codes) - 1}\x00'
    t = esc(re.sub(r'`([^`]+)`', keep, t))              # code first, so that bold text may contain code
    t = re.sub(r'\*\*(.+?)\*\*', r'<strong>\1</strong>', t); t = re.sub(r'\*(.+?)\*', r'<em>\1</em>', t)
    return re.sub('\x00(\\d+)\x00', lambda m: codes[int(m.group(1))], t)

# ---------------------------------------------------------------- cards
CARD, USES, PUSES = {}, {}, {}
for d in D:
    mod, varids = mods[d['mod']], {}
    su, pu = set(), set()
    fl = d['flat']
    if d['split'] is not None:
        stmt = strip_ws(fl[:d['split']], lead=False)
        proof = fl[d['split']:]
        if proof[0][1]['content'] == ':=': proof = proof[1:]
        proof = strip_ws(proof)
        # un-indent the proof by its common indentation
        stmt_html, proof_html = render(mod, stmt, su, varids), render(mod, proof, pu, varids)
    else:
        stmt_html, proof_html = render(mod, strip_ws(fl, lead=False), su, varids), None
    su.discard(d['name']); pu.discard(d['name'])
    USES[d['name']], PUSES[d['name']] = su, pu
    CARD[d['name']] = dict(d=d, stmt=stmt_html, proof=proof_html)
USEDBY = {n: [] for n in BY}
for d in D:
    for u in sorted(PUSES[d['name']] | USES[d['name']]):
        if d['kind'] == 'theorem' or u in USES[d['name']]: USEDBY[u].append(d['name'])
ORDER = {d['name']: i for i, d in enumerate(D)}
link = lambda n: f'<a class="zo" href="#L-{att(n)}">{esc(n)}</a>'
KIND = {'def': 'definition', 'abbrev': 'definition', 'structure': 'definition', 'inductive': 'definition', 'theorem': 'theorem'}

def card(name, main):
    c = CARD[name]; d = c['d']; is_thm = d['kind'] == 'theorem'
    h = [f'<div class="ld {"thm" if is_thm else "def"}{"" if main else " sup"}" id="L-{att(name)}" data-kind="{d["kind"]}">']
    label = ('lemma' if is_thm and not main else KIND[d['kind']])
    h.append(f'<div class="ld-h"><span class="ld-k">{label}</span> <span class="ld-n">{esc(name)}</span>'
             f'<a class="ld-src" href="{{{{REPO}}}}/blob/main/{FILES[d["mod"]]}#L{d["line"]}" title="the source on GitHub">{FILES[d["mod"]].split("/")[-1]}:{d["line"]}</a></div>')
    if d['doc']: h.append(f'<p class="ld-g">{gloss(d["doc"])}</p>')
    h.append(f'<pre class="lcode ls">{c["stmt"]}</pre>')
    h.append(f'<div class="ex" data-ex="{att(name)}" hidden></div>')
    if c['proof'] is not None:
        nlines = c['proof'].count('\n') + 1
        pu = sorted(PUSES[name], key=ORDER.get)
        h.append(f'<details class="lp"><summary>proof <span class="lp-n">{nlines} line{"s" if nlines != 1 else ""}</span></summary>')
        h.append(f'<pre class="lcode">{c["proof"]}</pre>')
        if pu: h.append('<p class="lu">uses ' + ' · '.join(link(u) for u in pu) + '</p>')
        h.append('</details>')
    ub = [u for u in sorted(set(USEDBY[name]), key=ORDER.get)]
    if ub:
        few = ub if len(ub) <= 10 else ub[:8]
        more = f' <details class="lum"><summary>and {len(ub) - 8} more</summary>' + ' · '.join(link(u) for u in ub[8:]) + '</details>' if len(ub) > 10 else ''
        h.append('<div class="lu lub">used in ' + ' · '.join(link(u) for u in few) + more + '</div>')
    h.append('</div>')
    return ''.join(h)

def count_label(names):
    nd = sum(1 for n in names if BY[n]['kind'] != 'theorem'); nt = len(names) - nd
    pl = lambda k, w: f'{k} {w}{"" if k == 1 else "s"}'
    return ' · '.join(x for x in [pl(nd, 'definition') if nd else '', pl(nt, 'theorem') if nt else ''] if x)

groups = {}
for gid, icon, title, intro, main, sup, suplabel in GROUPS:
    h = [f'<details class="lx" id="{gid}"><summary><svg class="pi"><use href="#{icon}"/></svg><span class="lx-b">Lean</span><span class="lx-t">{title}</span>'
         f'<span class="lx-n">{count_label(main + sup)}</span></summary><div class="lx-body">']
    h.append(f'<p class="lx-i">{intro}</p>')
    h.append('<div class="ex ex-g" id="leanLive"></div>' if gid == 'lean-rule' else f'<div class="ex ex-g" data-ex="@{gid}" hidden></div>')
    h += [card(n, True) for n in main]
    if sup:
        h.append(f'<details class="lx-s"><summary>{len(sup)} more: {suplabel}</summary>')
        h += [card(n, False) for n in sup]
        h.append('</details>')
    h.append('</div></details>')
    groups[gid] = ''.join(h)

def code_lines(path):
    """lines of Lean code: no comments, no docstrings, no blank lines"""
    t = open(path, encoding='utf-8').read()
    t = re.sub(r'/-.*?-/', '', t, flags=re.S)
    return sum(1 for l in t.split('\n') if l.split('--')[0].strip())
lines = {m: code_lines(os.path.join(PROJECT, FILES[m])) for m in MODS}
stats = dict(decls=len(D), defs=sum(1 for d in D if d['kind'] != 'theorem'), thms=sum(1 for d in D if d['kind'] == 'theorem'), lines=lines)
json.dump(groups, open(os.path.join(OUT, 'lean-panels.json'), 'w', encoding='utf-8'), ensure_ascii=False)
data = dict(X=X.rows, Y=Y.rows, K=K.rows, S=S.rows, G=GS.rows, stats=stats)
open(os.path.join(OUT, 'lean-hover.js'), 'w', encoding='utf-8').write('const LX = ' + json.dumps(data, ensure_ascii=False, separators=(',', ':')) + ';\n')
print('groups', {k: len(v) for k, v in groups.items()})
print('total html', sum(len(v) for v in groups.values()), 'data', os.path.getsize(os.path.join(OUT, 'lean-hover.js')))
print('tables', len(X.rows), len(Y.rows), len(K.rows), len(S.rows), len(GS.rows), stats)
