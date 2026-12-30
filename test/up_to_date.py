#!/usr/bin/env python3
"""Does everything that is made from the proof fit to it?

1. `lake comparator` is asked about every theorem in Statements.lean (and in entropy/EntropyStatement.lean).
2. The page shows all definitions and theorems with their comments as they are in the Lean files, at the right lines.

Whether the proof is right is not asked here; that is what `lake build` and `lake comparator` are for."""
import html, json, os, re, sys
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
FILES = [f'Powersort/{m}.lean' for m in ('Power', 'Tree', 'Policy', 'Invariant', 'Main', 'Sort', 'Powerloop')] + ['entropy/PowersortEntropy.lean']
problems = 0
def report(ok, what, hint=''):
    global problems
    print(('ok    ' if ok else 'FAIL  ') + what + ('' if ok else hint)); problems += not ok
def read(f): return open(os.path.join(ROOT, f), encoding='utf-8').read()
def code(t): return re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', '', t, flags=re.S))      # without comments
def flat(t): return re.sub(r'\s+', ' ', t).strip()
def text(h): return html.unescape(re.sub(r'<[^>]+>', '', h))
def plain(doc): return re.sub(r'[`*]', '', flat(doc))

for statements, config in (('Statements.lean', 'comparator.json'), ('entropy/EntropyStatement.lean', 'entropy/comparator.json')):
    there = {'Powersort.' + n for n in re.findall(r'\btheorem (\S+)', code(read(statements)))}
    asked = set(json.loads(read(config))['theorem_names'])
    report(there == asked, f'{config} asks about all theorems in {statements} ({len(there)})', f': {sorted(there ^ asked)}')

source = {f: read(f) for f in FILES}
all_code, all_docs = ' '.join(flat(code(t)) for t in source.values()), {plain(d) for t in source.values() for d in re.findall(r'/--(.*?)-/', t, re.S)}
declared = len(re.findall(r'(?m)^(?:@\[[^\]]*\]\s*)?(?:private |noncomputable )*(?:def|theorem|abbrev|structure|inductive) ', '\n'.join(code(t) for t in source.values())))
cards, old = re.split(r'(?=<div class="ld )', ''.join(json.loads(read('page/generated/lean-panels.json')).values()))[1:], []
for card in cards:
    name = html.unescape(re.search(r'id="L-([^"]+)"', card).group(1))
    parts = [flat(code(text(b))) for b in re.findall(r'<pre class="lcode[^"]*">(.*?)</pre>', card, re.S)]       # statement and proof
    doc = re.search(r'<p class="ld-g">(.*?)</p>', card, re.S)
    f, line = re.search(r'/blob/main/([^#"]+)#L(\d+)', card).groups()
    here = re.sub(r'^/--.*?-/\s*', '', '\n'.join(source[f].split('\n')[int(line) - 1:]), flags=re.S).split('\n')[0]
    if ' := '.join(parts) not in all_code or not doc or plain(text(doc.group(1))) not in all_docs or name.split('.')[-1] not in here: old.append(name)
report(not old and declared == len(cards), f'the page shows all {declared} definitions and theorems as they are here',
       f'. Out of date: {old or f"{len(cards)} on the page"}. Run page/leanweb/extract.sh')

sys.exit(problems > 0)
