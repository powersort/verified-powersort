"""Decode SubVerso module exports into declarations with flat token streams."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
J = os.path.join(HERE, '..', 'json')
MODS = ['Power', 'Tree', 'Policy', 'Invariant', 'Main', 'Sort', 'Powerloop', 'Entropy']
FILES = {m: f'Powersort/{m}.lean' for m in MODS}; FILES['Entropy'] = 'entropy/PowersortEntropy.lean'
OPEN, CLOSE = set('([{⟨'), set(')]}⟩')

class Mod:
    def __init__(self, name):
        d = json.load(open(os.path.join(J, name + '.json'), encoding='utf-8'))
        self.name, self.code, self.toks, self.goals, self.items = name, d['data']['code'], d['data']['tokens'], d['data']['goals'], d['items']
    def flat(self, cid, tac=(), out=None):
        """leaves: (kind, payload, tacpath) with kind in tok/text"""
        if out is None: out = []
        node = self.code[str(cid)]
        if 'token' in node: out.append(('tok', self.toks[str(node['token']['tok'])], tac))
        elif 'text' in node: out.append(('text', node['text']['str'], tac))
        elif 'seq' in node:
            for c in node['seq']['highlights']: self.flat(c, tac, out)
        elif 'tactics' in node:
            t = node['tactics']; self.flat(t['content'], tac + ((cid, tuple(t['info'])),), out)
        elif 'span' in node: self.flat(node['span']['content'], tac, out)
        elif 'point' in node or 'unparsed' in node: pass
        else: raise ValueError(node.keys())
        return out
    def text(self, cid): return ''.join(tk_text(x) for x in self.flat(cid))

def tk_text(x): return x[1]['content'] if x[0] == 'tok' else x[1]
def kind(tok):
    k = tok['kind']; return (k, {}) if isinstance(k, str) else next(iter(k.items()))
def short(name):
    parts = [p for p in name if not (isinstance(p, int))]
    if parts and parts[0] == '_private':   # _private.<module...>.0.<name...>
        i = name.index(0); parts = [p for p in name[i + 1:]]
    if parts and parts[0] == 'Powersort': parts = parts[1:]
    return '.'.join(parts)

def decls(mod):
    """one dict per declaration item"""
    out = []
    for it in mod.items:
        if it['kind'] != 'Lean.Parser.Command.declaration': continue
        fl = mod.flat(it['code'])
        # leading docstring
        doc = None; i = 0
        while i < len(fl) and fl[i][0] == 'text' and not fl[i][1].strip(): i += 1
        if i < len(fl) and fl[i][0] == 'tok' and kind(fl[i][1])[0] == 'docComment':
            doc = fl[i][1]['content']; i += 1
            while i < len(fl) and fl[i][0] == 'text' and not fl[i][1].strip(): i += 1
        fl = fl[i:]
        while fl and fl[-1][0] == 'text' and not fl[-1][1].strip(): fl.pop()
        kws = []
        for x in fl:
            if x[0] == 'tok' and kind(x[1])[0] == 'keyword': kws.append(x[1]['content'])
            elif x[0] == 'tok': break
        dk = next(k for k in kws if k in ('def', 'theorem', 'inductive', 'structure', 'abbrev', 'instance'))
        name = None
        for x in fl:
            if x[0] == 'tok':
                k, v = kind(x[1])
                if k == 'const' and v.get('isDef'): name = v['name']; break
        if name is None: raise ValueError('no name ' + str(it['defines']))
        # split statement / proof (theorems only)
        split = None
        if dk == 'theorem':
            depth = 0
            for j, x in enumerate(fl):
                if x[0] != 'tok': continue
                c = x[1]['content']
                if c in OPEN: depth += 1
                elif c in CLOSE: depth -= 1
                elif depth == 0 and c in (':=', '|') and kind(x[1])[0] in ('delim', 'keyword', 'operator', 'separator'):
                    split = j; break
            if split is None: raise ValueError('no split in ' + short(name))
        out.append(dict(mod=mod.name, name=short(name), full=name, kind=dk, private='private' in kws, doc=doc, flat=fl, split=split,
                        defines=[d for d in it['defines']], line=it['range']['start']['line'] if it['range'] else None))
    return out
