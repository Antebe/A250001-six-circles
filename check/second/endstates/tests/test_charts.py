"""test_charts.py -- charts and facts together at real degenerate positions.  Random parameters of a chart of touchpt (or of fivept) give a sphere and six planes with the triple points and
contacts of the state (another state, one that exists);  geom.state_of reads which state (A, key, Z, W) it is, from a drawing next to it;  then the facts of THAT state are built with the same chart as
polynomials (system.py / five.py) and evaluated at the parameters: every sign has to be right.   Half of the samples are taken near the end state itself: from the signs of its case, moved by a random
search that makes as many of its own inequalities true as possible.
usage: test_charts.py SEED COUNT [names: touch0 .. five98346 ..]"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, os, json, gzip, random, time, math
from fractions import Fraction as Fr
import mpmath as mp
import numpy as np
import arr, geom, facts, chart, system, five, refute
from arr import Bad, C6
HERE = os.path.dirname(os.path.abspath(__file__)); CERT = SIX + '/proofs/keyflow/touchpt/'
ST = json.load(open(SIX + '/check/second/endstates/data/states.json')); MAPS = arr.read_maps(); VAL = {}


def ev(p, val):
    """the value of a polynomial at rational values, exactly"""
    pw = {}; s = Fr(0)
    for m, c in p.to_dict().items():
        t = Fr(int(c))
        for i, e in enumerate(m):
            if e:
                k = (i, int(e))
                if k not in pw: pw[k] = val[i] ** int(e)
                t *= pw[k]
        s += t
    return s


class Numeric:
    """the inequalities of a system as arrays, for fast evaluation at many points (logarithms of the absolute values of the parameters)"""
    def __init__(s, polys, n):
        s.E = [np.array([list(map(int, m)) for m in p.to_dict()], dtype=float) for p in polys]; s.C = [np.array([float(int(c)) for c in p.to_dict().values()]) for p in polys]; s.n = n
    def margins(s, Y, sign):
        """rows: points;  the values divided by the sum of the absolute values of the terms"""
        out = np.empty((len(Y), len(s.E)))
        for j, (E, C) in enumerate(zip(s.E, s.C)):
            L = Y @ E.T; L -= L.max(axis=1, keepdims=True); X = np.exp(L); S = np.prod(np.where(E[None, :, :] % 2 == 1, sign[None, None, :], 1), axis=2)[0] * C
            out[:, j] = X @ S / (X @ np.abs(C))
        return out


class Touch:
    def __init__(s, name):
        s.name = name; s.cert = json.load(gzip.open(CERT + name[5:] + '.json.gz')); t = ST[name]; s.S = arr.State(MAPS[t['map']], t['key'], t['Z'], t['W']); s.ch, F, FF, s.polys, s.so = system.build(s.S, s.cert)
        s.case = list(system.sign_cases(s.ch, FF, s.polys, s.so))[0]; s.names = chart.NAMES; s.free = [n for n in s.names if n[0] == 'q' or int(n[1:]) < s.ch.n]; s.solve = s.so.t if s.so else None
        s.free = [n for n in s.free if n != s.solve]; s.sign = np.array([s.case[0].get(n, 1) for n in s.names], dtype=float); s.want = np.array([s.case[1][j] for j in range(len(s.polys))], dtype=float); s.num = Numeric(s.polys, len(s.names))
    def position(s, val):
        """(Q, H, e) for the values {name: rational}"""
        v = [val.get(n, Fr(0)) for n in s.names]
        if s.solve:
            B = ev(s.so.B, v)
            if B == 0: return None
            v[s.names.index(s.solve)] = -ev(s.so.A, v) / B
            if s.solve[0] == 'q' and v[s.names.index(s.solve)] <= 0: return None
        q = {(i, j): v[k] for k, (i, j) in enumerate(chart.QIJ)}; Q = [[Fr(0) if i == j else -q[min(i, j), max(i, j)] for j in range(4)] for i in range(4)]; H = [[ev(x, v) for x in s.ch.H[c]] for c in C6]; return Q, H, [Fr(1)] * 4, v
    def facts(s, S):
        ch, F, FF, polys, so = system.build(S, s.cert); return FF, polys, so
    parsign = True


class Five:
    def __init__(s, name):
        s.name = name; s.i = int(name[4:]); t = ST[name]; s.S = arr.State(MAPS[s.i], t['key'], t['Z'], ()); s.names = five.NAMES; F = five.polynomials(s.S, s.i); s.case = list(five.cases(s.i, F))[0]; s.polys = s.case[3]; s.free = list(s.names); s.solve = None
        s.sign = np.array([s.case[0].get(n, 0) or 1 for n in s.names], dtype=float); s.want = np.array([s.case[1].get(j, 0) for j in range(len(s.polys))], dtype=float); s.num = Numeric(s.polys, len(s.names))
    def position(s, val):
        v = [val[n] for n in s.names]; c = v[2]
        if not -1 < c < 1: return None
        Q = [[Fr(0), Fr(0), Fr(0), Fr(-1, 2)], [Fr(0), Fr(1), c, Fr(0)], [Fr(0), c, Fr(1), Fr(0)], [Fr(-1, 2), Fr(0), Fr(0), Fr(0)]]; return Q, [[ev(x, v) for x in five.CHART[s.i]['circles'][d]] for d in C6], [Fr(1), Fr(0), Fr(0), Fr(1)], v
    def facts(s, S):
        F = five.polynomials(S, s.i); return five.cases_factored(F)


def sample(T, rnd, near):
    """random values of the parameters;  near: a local search that makes the inequalities of the end state true as far as possible"""
    n = len(T.names); scale = rnd.choice((.3, 1, 2)); y = np.array([rnd.gauss(0, scale) for _ in range(n)]); sg = T.sign.copy()
    if isinstance(T, Five): sg[2] = rnd.choice((-1, 1)); sg[3:] = [x if T.case[0].get(m) else rnd.choice((-1, 1)) for m, x in zip(T.names[3:], sg[3:])]; y[2] = -abs(rnd.gauss(0, 1))
    if not near: sg = np.array([1 if m[0] in 'qab' and m not in 'B' else rnd.choice((-1, 1)) for m in T.names], dtype=float)
    else:
        rng = np.random.default_rng(rnd.randrange(2 ** 32)); step = .6
        def score(Y): M = T.num.margins(Y, sg) * T.want; return np.minimum(M, .02).sum(axis=1)
        best = score(y[None])[0]
        for _ in range(rnd.choice((3, 10, 30))):
            Y = y + rng.normal(0, step, (40, n)); f = score(Y); k = int(np.argmax(f))
            if f[k] > best: best, y = f[k], Y[k]
            else: step *= .8
    val = {m: Fr(math.exp(v)).limit_denominator(10 ** 6) * int(g) for m, v, g in zip(T.names, y, sg) if m in T.free}
    if isinstance(T, Five): val['c'] = max(min(val['c'], Fr(999, 1000)), Fr(-999, 1000))
    return val if all(v != 0 for v in val.values()) else None


def run(T, rnd, near):
    """None (no position), 'undecided', or (number of facts, wrong facts, number of inequalities of the end state that hold)"""
    val = sample(T, rnd, near); r = val and T.position(val)
    if not r: return None
    Q, H, e, v = r; VAL['v'] = v; f = lambda M: [[mp.mpf(x.numerator) / x.denominator for x in row] for row in M]
    Qm = mp.matrix(f(Q)); neg = sum(x < 0 for x in mp.eigsy(Qm)[0])
    if neg != 1: return None
    o = [rnd.choice((1, -1)) for _ in C6]; h = [[x * o[c] for x in H[c]] for c in C6]; h = [[x / max(map(abs, row)) for x in row] for row in f(h)]
    try: P = geom.Pos(f(Q), h, f([e])[0])
    except (Bad, ZeroDivisionError): return None
    if not all(geom.bil(P.D, x, x) > 0 for x in P.H): return None
    try: S, pts, om, _ = geom.state_of(P, T.S.z, T.S.w, turn={z: rnd.choice((1, -1)) for z in T.S.z}); o1 = geom.o1_of(P, S)
    except Bad: return 'undecided'
    FF, polys, so = T.facts(S); sg = [(-1 if x < 0 else 1 if x > 0 else 0) for x in (ev(p, v) for p in polys)]; un = {f'o{c}': o[c] for c in C6} | {'o': om, "o'": o1} | {n: (1 if x > 0 else -1) for n, x in zip(T.names, v)}
    bad = []
    for name, K, u, s in FF:
        t = 1
        for k in K: t *= sg[k]
        for x in u: t *= un[x]
        if t != s: bad.append((name, t, s))
    own = sum((ev(p, v) > 0) - (ev(p, v) < 0) == w for p, w in zip(T.polys, T.want) if w); return len(FF), bad, own, S


if __name__ == '__main__':
    seed, count = int(sys.argv[1]), int(sys.argv[2]); names = sys.argv[3:] or list(ST); rnd = random.Random(seed); t = time.time(); tot = {}
    for nm in names:
        if nm == 'touch8': continue
        T = Touch(nm) if nm[0] == 't' else Five(nm); n = und = fac = wrong = 0; best = 0; states = set(); tries = 0
        while n < count and tries < 60 * count:
            tries += 1; r = run(T, rnd, tries % 2)
            if r is None: continue
            if r == 'undecided': und += 1; continue
            n += 1; fac += r[0]; best = max(best, r[2]); states.add((tuple(sorted(map(str, r[3].A.cyc.items()))), r[3].key))
            if r[1]: wrong += 1; print('WRONG', nm, r[1][:5], flush=True)
        tot[nm] = n, fac, wrong, und; print(nm, 'positions', n, 'of', tries, 'facts', fac, 'positions with a wrong fact', wrong, 'undecided', und, 'different states', len(states), f'closest: {best} of {int((T.want != 0).sum())} inequalities of the end state', f'{time.time() - t:.0f}s', flush=True)
    print('END positions', sum(x[0] for x in tot.values()), 'facts', sum(x[1] for x in tot.values()), 'wrong', sum(x[2] for x in tot.values()), 'undecided', sum(x[3] for x in tot.values()))
