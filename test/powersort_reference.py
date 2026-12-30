#!/usr/bin/env python3
"""
Reference implementations of the Powersort merge policy on run lengths.

Ground truth for the definitions in Lean (see ../docs/proof.md).  Three layers:

  1. `powersort_paper`   -- Algorithm 2 of Munro & Wild (ESA 2018, arXiv:1805.04154),
                            transliterated line by line, acting on run lengths only
                            (merging is symbolic: a merge builds a tree node).
  2. `powersort_model`   -- the functional formulation that the Lean code mirrors
                            (`poles`, `power`, `collapse`, `step`, `powersortTree`,
                            `columns`).
  3. `powersort_cpython` -- CPython's variant (`powerloop`, `found_new_run`,
                            `merge_force_collapse` from Objects/listobject.c).
                            NOT the object of the formalization; included to document
                            where CPython deviates from the paper (final collapse).

Trees are nested tuples:  ('leaf', L)  |  ('node', p, left, right)   (p = node power).

Run `python3 powersort_reference.py` for the self-test (exhaustive over all
compositions of n <= 16 plus random inputs).
"""
from fractions import Fraction
from math import floor, log2
import itertools, random, sys

# ----------------------------------------------------------------------------
# trees
# ----------------------------------------------------------------------------
def leaf(L):            return ('leaf', L)
def node(p, l, r):      return ('node', p, l, r)
def size(t):            return t[1] if t[0] == 'leaf' else size(t[2]) + size(t[3])
def leaves(t):          return [t[1]] if t[0] == 'leaf' else leaves(t[2]) + leaves(t[3])
def cost(t):            # merge cost: sum of sizes of all internal nodes
    return 0 if t[0] == 'leaf' else size(t) + cost(t[2]) + cost(t[3])
def leaf_depths(t, d=0):  # list of (L, depth), left to right
    if t[0] == 'leaf': return [(t[1], d)]
    return leaf_depths(t[2], d + 1) + leaf_depths(t[3], d + 1)
def columns(t):         # list of (L, levels of the merges above this run, top down), left to right
    if t[0] == 'leaf': return [(t[1], [])]
    return [(L, [t[1]] + ps) for (L, ps) in columns(t[2]) + columns(t[3])]
def powers_inorder(t):
    return [] if t[0] == 'leaf' else powers_inorder(t[2]) + [t[1]] + powers_inorder(t[3])
def shape(t):           # forget the powers
    return t if t[0] == 'leaf' else ('node', shape(t[2]), shape(t[3]))

# ----------------------------------------------------------------------------
# 1. Paper: Algorithm 2 (1-based positions, exact rational arithmetic)
# ----------------------------------------------------------------------------
def node_power_paper(s1, e1, s2, e2, n):
    n1 = e1 - s1 + 1
    n2 = e2 - s2 + 1
    a = (Fraction(s1) + Fraction(n1, 2) - 1) / n
    b = (Fraction(s2) + Fraction(n2, 2) - 1) / n
    l = 0
    while floor(a * 2**l) == floor(b * 2**l):
        l += 1
    return l

def powersort_paper(runs):
    """runs: list of positive run lengths.  Returns (tree, max height of stack X)."""
    n = sum(runs)
    ends, e = [], 0
    for L in runs:
        e += L
        ends.append(e)
    it = iter(ends)                      # ExtendRunRight is "next run boundary"
    X, P = [], []                        # stack of runs (as (s, e, tree)), stack of powers
    maxh = 0
    s1, e1 = 1, next(it)
    cur = leaf(e1 - s1 + 1)              # tree of the run A[s1..e1]
    while e1 < n:
        s2 = e1 + 1; e2 = next(it)
        p = node_power_paper(s1, e1, s2, e2, n)
        while P and P[-1] > p:
            q = P.pop()
            (s0, e0, t0) = X.pop()
            s1, cur = s0, node(q, t0, cur)      # (s1,e1) := Merge(X.pop(), A[s1..e1])
        X.append((s1, e1, cur)); P.append(p)
        maxh = max(maxh, len(X))
        assert all(P[i] < P[i + 1] for i in range(len(P) - 1)), "stack powers not strictly increasing"
        s1, e1 = s2, e2
        cur = leaf(e1 - s1 + 1)
    while X:
        q = P.pop()
        (s0, e0, t0) = X.pop()
        s1, cur = s0, node(q, t0, cur)
    return cur, maxh

# ----------------------------------------------------------------------------
# 2. Functional model (this is what the Lean definitions mirror)
# ----------------------------------------------------------------------------
def poles(n, l, a):
    """number of poles that reach level l, at or to the left of the doubled midpoint a"""
    return a * 2**l // (2 * n)

def power(n, a, b):
    """least l with poles(n,l,a) < poles(n,l,b);  a < b doubled midpoints"""
    l = 0
    while not poles(n, l, a) < poles(n, l, b):
        l += 1
    return l

def collapse(p, stack, cur):
    """stack: list of (tree, power), top = last.  Merge while top power > p."""
    stack = list(stack)
    while stack and stack[-1][1] > p:
        t, q = stack.pop()
        cur = node(q, t, cur)
    return stack, cur

def step(n, state, L):
    """process the next run of length L"""
    stack, cur, s, Lc = state            # cur = tree ending in the current run (start s, length Lc)
    a = 2 * s + Lc                       # doubled midpoint of current run
    b = a + Lc + L                       # doubled midpoint of the new run
    p = power(n, a, b)
    stack, cur = collapse(p, stack, cur)
    return (stack + [(cur, p)], leaf(L), s + Lc, L)

def powersort_model(runs, trace=None):
    n = sum(runs)
    state = ([], leaf(runs[0]), 0, runs[0])
    for L in runs[1:]:
        state = step(n, state, L)
        if trace is not None: trace.append(state)
    stack, cur, _, _ = state
    _, t = collapse(0, stack, cur)       # final loop = collapse with sentinel power 0
    return t

# ----------------------------------------------------------------------------
# 3. CPython (Objects/listobject.c), minrun/galloping/run detection stripped
# ----------------------------------------------------------------------------
def powerloop(s1, n1, n2, n):
    result = 0
    assert s1 >= 0 and n1 > 0 and n2 > 0 and s1 + n1 + n2 <= n
    a = 2 * s1 + n1
    b = a + n1 + n2
    while True:
        result += 1
        if a >= n:
            assert b >= a
            a -= n; b -= n
        elif b >= n:
            break
        assert a < b < n
        a <<= 1; b <<= 1
    return result

def powersort_cpython(runs, paper_final_collapse=False):
    n = sum(runs)
    pending = []                         # entries [start, len, power, tree]
    def merge_at(i):
        a, b = pending[i], pending[i + 1]
        pending[i:i + 2] = [[a[0], a[1] + b[1], b[2], node(a[2], a[3], b[3])]]
    s = 0
    for n2 in runs:
        if pending:                      # found_new_run
            s1, n1 = pending[-1][0], pending[-1][1]
            p = powerloop(s1, n1, n2, n)
            while len(pending) > 1 and pending[-2][2] > p:
                merge_at(len(pending) - 2)
            assert len(pending) < 2 or pending[-2][2] < p
            pending[-1][2] = p
        pending.append([s, n2, None, leaf(n2)])
        s += n2
    while len(pending) > 1:              # merge_force_collapse
        i = len(pending) - 2
        if not paper_final_collapse and i > 0 and pending[i - 1][1] < pending[i + 1][1]:
            i -= 1
        merge_at(i)
    return pending[0][3]

# ----------------------------------------------------------------------------
# checks: every lemma the plan relies on
# ----------------------------------------------------------------------------
def cartesian(runs, pows):
    """min-oriented Cartesian tree of the boundary powers (unique: no ties at the min)"""
    if len(runs) == 1: return leaf(runs[0])
    m = min(pows)
    assert pows.count(m) == 1, "tie at range minimum"
    j = pows.index(m)
    return node(m, cartesian(runs[:j + 1], pows[:j]), cartesian(runs[j + 1:], pows[j + 1:]))

def entropy(runs):
    n = sum(runs)
    return sum(L / n * log2(n / L) for L in runs)

def heap_ordered(t):
    if t[0] == 'leaf': return True
    for c in (t[2], t[3]):
        if c[0] == 'node' and not c[1] > t[1]: return False
    return heap_ordered(t[2]) and heap_ordered(t[3])

def check(runs):
    n, r = sum(runs), len(runs)
    starts = [sum(runs[:i]) for i in range(r)]
    A = [2 * starts[i] + runs[i] for i in range(r)]              # doubled midpoints
    pows = [power(n, A[i], A[i + 1]) for i in range(r - 1)]

    # power: three definitions agree; 1 <= power <= floor(lg n) + 1
    for i in range(r - 1):
        s1 = starts[i] + 1; e1 = s1 + runs[i] - 1; s2 = e1 + 1; e2 = s2 + runs[i + 1] - 1
        assert pows[i] == node_power_paper(s1, e1, s2, e2, n)
        assert pows[i] == powerloop(starts[i], runs[i], runs[i + 1], n)
        assert 1 <= pows[i] <= n.bit_length()                   # bit_length = floor(lg n)+1
    # no-tie lemma: between two boundaries of equal power lies one of smaller power
    for i in range(r - 1):
        for j in range(i + 1, r - 1):
            if pows[i] == pows[j]:
                assert min(pows[i + 1:j], default=10**9) < pows[i]

    trace = []
    t_model = powersort_model(runs, trace)
    t_paper, maxh = powersort_paper(runs)
    assert t_model == t_paper
    assert t_model == powersort_cpython(runs, paper_final_collapse=True)
    assert leaves(t_model) == list(runs)
    assert powers_inorder(t_model) == pows
    assert heap_ordered(t_model)
    assert t_model == cartesian(list(runs), pows)
    # stack: strictly increasing powers, height <= floor(lg n) + 1
    for (stack, cur, s, Lc) in trace:
        ps = [q for (_, q) in stack]
        assert all(ps[i] < ps[i + 1] for i in range(len(ps) - 1))
        assert len(stack) <= n.bit_length()
    assert maxh <= n.bit_length()
    # columns: at most one slab per level above every run, all inside its box
    ld = leaf_depths(t_model)
    assert [(L, len(ps)) for (L, ps) in columns(t_model)] == ld
    for (L, ps) in columns(t_model):
        assert all(p < q for p, q in zip(ps, ps[1:]))
        assert all(1 <= p <= (n // L).bit_length() + 1 for p in ps)   # floor(lg(n/L)) + 2
    # hence the depth bound; merge cost, counted in two ways
    for (L, d) in ld:
        assert L * 2**d < 4 * n
    M = cost(t_model)
    assert M == sum(L * d for (L, d) in ld)
    assert M <= n * (entropy(runs) + 2) + 1e-9
    return M

def compositions(n):
    for mask in range(1 << (n - 1)):
        runs, L = [], 1
        for i in range(n - 1):
            if mask >> i & 1: runs.append(L); L = 1
            else: L += 1
        runs.append(L)
        yield runs

def selftest(nmax=16, nrandom=20000, seed=1):
    cnt = 0
    for n in range(1, nmax + 1):
        for runs in compositions(n):
            check(runs); cnt += 1
    rng = random.Random(seed)
    for _ in range(nrandom):
        r = rng.randint(1, 40)
        hi = rng.choice([1, 2, 3, 10, 100, 10**4, 10**6])
        runs = [rng.randint(1, hi) for _ in range(r)]
        check(runs); cnt += 1
    print(f"all checks passed on {cnt} inputs")

def cpython_deviation(nmax=16):
    """How often / how much does CPython's merge_force_collapse change the merge tree?"""
    diff = tot = 0; worst = (0, None); viol = None
    for n in range(1, nmax + 1):
        for runs in compositions(n):
            tot += 1
            tp = powersort_model(runs); tc = powersort_cpython(runs)
            if shape(tp) != shape(tc):
                diff += 1
                d = cost(tc) - cost(tp)
                if d > worst[0]: worst = (d, list(runs))
            if cost(tc) > n * (entropy(runs) + 2) + 1e-9 and viol is None: viol = list(runs)
    print(f"CPython final collapse: tree differs on {diff}/{tot} inputs (n<={nmax}); "
          f"largest cost increase {worst}; n(H+2) violated: {viol}")

if __name__ == '__main__':
    selftest()
    cpython_deviation()
