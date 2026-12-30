"""frame: the projective frame of paper section 10, written for this review.
Planes 0..3 are the coordinate forms, plane 4 = (1,1,1,1), plane 5 = (a, b, c, d) where the chamber 'order' lists the symbols
(0 = the number 0, 1..4 = a..d) in increasing order of their values and g_0..g_3 > 0 are the gaps between consecutive values.
Polynomials in the gaps (or in other variables): dicts {exponent tuple: int}.  Triple point X_abc (a < b < c): x_l = (-1)^l times
the 3x3 minor of the rows a, b, c without column l (the convention of the certificates)."""
import itertools
from fractions import Fraction

NV = 4
ONE = {(0,) * NV: 1}


def padd(p, q, f=1):
    r = dict(p)
    for k, v in q.items():
        t = r.get(k, 0) + f * v
        if t: r[k] = t
        else: r.pop(k, None)
    return r


def pmul(p, q):
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(a + b for a, b in zip(k1, k2)); t = r.get(k, 0) + v1 * v2
            if t: r[k] = t
            else: r.pop(k, None)
    return r


def pscale(p, f): return {k: f * v for k, v in p.items()} if f else {}


def peval(p, x):
    out = 0
    for k, v in p.items():
        t = v
        for xi, e in zip(x, k):
            if e: t = t * xi ** e
        out += t
    return out


def gap(t): return {tuple(int(i == t) for i in range(NV)): 1}


def planes(order):
    """the six planes as rows of 4 polynomials in the gaps"""
    pos = {sym: t for t, sym in enumerate(order)}; H = [[ONE if c == r else {} for c in range(4)] for r in range(4)] + [[ONE] * 4]
    row = []
    for sym in range(1, 5):
        lo, hi = sorted((pos[0], pos[sym])); sg = 1 if pos[sym] > pos[0] else -1; p = {}
        for t in range(lo, hi): p = padd(p, gap(t), sg)          # gap t lies between the positions t and t + 1
        row.append(p)
    return H + [row]


def det3(m):
    r = {}
    for (a, b, c), s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((1, 0, 2), -1), ((2, 1, 0), -1)):
        r = padd(r, pmul(pmul(m[0][a], m[1][b]), m[2][c]), s)
    return r


def det4(rows):
    r = {}
    for c in range(4):
        if rows[0][c]: r = padd(r, pmul(rows[0][c], det3([[x[k] for k in range(4) if k != c] for x in rows[1:]])), (-1) ** c)
    return r


def cofactor(rows):
    return [pscale(det3([[r[c] for c in range(4) if c != l] for r in rows]), (-1) ** l) for l in range(4)]


TRI = list(itertools.combinations(range(6), 3))


class Frame:
    def __init__(s, order):
        s.order = tuple(order); s.H = planes(order); s.X = {t: cofactor([s.H[i] for i in t]) for t in TRI}
        s.minor = {S: det4([s.H[i] for i in S]) for S in itertools.combinations(range(6), 4)}
        for S, d in s.minor.items():
            assert d and len({v > 0 for v in d.values()}) == 1, ('minor without constant sign', order, S)
        s.msign = {S: (1 if next(iter(d.values())) > 0 else -1) for S, d in s.minor.items()}

    def num(s, g):
        """planes and triple points at a point g (Fractions or ints)"""
        H = [[peval(p, g) for p in row] for row in s.H]; X = {t: [peval(p, g) for p in s.X[t]] for t in TRI}
        return H, X


def dot(a, b): return sum(x * y for x, y in zip(a, b))
