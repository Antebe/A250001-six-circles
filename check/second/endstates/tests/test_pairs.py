"""test_pairs.py -- the formulas of refute.together for every pair of restrictions, with the coefficients as variables:  f = f0 + f1 X + f2 X^2, g = g0 + g1 X + g2 X^2, n / d, n' / d'.  For many random
integer values for which both restrictions hold at a random X, every clause must have an alternative with all polynomials > 0 (exact integers).  Counts how often each alternative is the only true one
(so an alternative that is missing, or a wrong sign, would be noticed).     usage: test_pairs.py SEED COUNT"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, random
from collections import Counter
from flint import fmpz_mpoly_ctx, Ordering
import refute
N = ['f0', 'f1', 'f2', 'g0', 'g1', 'g2', 'n', 'd', 'n1', 'd1']; C = fmpz_mpoly_ctx.get(N, Ordering.lex); f0, f1, f2, g0, g1, g2, n, d, n1, d1 = C.gens()
F, G = [f0, f1, f2], [g0, g1, g2]; KIND = {'>': ('>', n, d), '<': ('<', n1, d1)}


def compiled(p):
    T = [(int(c), [(i, int(e)) for i, e in enumerate(m) if e]) for m, c in p.to_dict().items()]
    def ev(v):
        s = 0
        for c, m in T:
            for i, e in m: c *= v[i] ** e
            s += c
        return s
    return ev


rnd = random.Random(int(sys.argv[1])); count = int(sys.argv[2])
pairs = [('>', '<'), ('>', 'lo'), ('<', 'hi'), ('>', 'in'), ('<', 'in'), ('hi', 'lo'), ('lo', 'in'), ('hi', 'in'), ('in', 'in')]
def quad(kind, X):
    """random coefficients with the restriction `kind` at X = p / q"""
    p, q = X
    for _ in range(200):
        z = rnd.choice((3, 30)); c2 = rnd.randint(1, z) * (-1 if kind == 'in' else 1); c1 = rnd.randint(-4 * z, 4 * z); c0 = rnd.randint(-4 * z, 4 * z); f = c0 * q * q + c1 * p * q + c2 * p * p; s = c1 * q + 2 * c2 * p
        if f <= 0 or c1 * c1 == 4 * c0 * c2 or c0 == 0 or c1 == 0: continue
        if kind == 'in' or (kind == 'hi' and s > 0) or (kind == 'lo' and s < 0): return [c0, c1, c2]
    return None
for a, b in pairs:
    A = KIND.get(a) or (a, F); B = KIND.get(b) or (b, G); L = refute.together(A, B); ev = [[[compiled(p) for p in alt] for alt in cl] for cl in L]; only = Counter(); done = false = 0
    # the same formulas have to come out when the two restrictions are exchanged
    M = refute.together(B, A); assert [[[str(p) for p in x] for x in cl] for cl in M] == [[[str(p) for p in x] for x in cl] for cl in L] or a == b
    while done < count:
        X = (rnd.randint(1, 40), rnd.randint(1, 40)); v = [0] * 10
        u = quad(a, X) if a in ('hi', 'lo', 'in') else [0] * 3; w = quad(b, X) if b in ('hi', 'lo', 'in') else [0] * 3
        if u is None or w is None: continue
        v[0:3] = u; v[3:6] = w
        if a == '>': v[7] = rnd.randint(1, 40); v[6] = rnd.randint(-40, (X[0] * v[7] - 1) // X[1])
        if '<' in (a, b): v[9] = rnd.randint(1, 40); v[8] = X[0] * v[9] // X[1] + rnd.randint(1, 40)
        done += 1
        for i, cl in enumerate(ev):
            vals = [[p(v) for p in alt] for alt in cl]
            if any(x == 0 for alt in vals for x in alt): continue                                    # the point is not generic
            t = [all(x > 0 for x in alt) for alt in vals]
            if not any(t): false += 1; print('FALSE', a, b, i, v, X, flush=True)
            elif sum(t) == 1: only[i, t.index(True)] += 1
    print(a, b, 'clauses', [len(c) for c in L], 'tests', done, 'false', false, 'only alternative', dict(sorted(only.items())), flush=True)
