"""boxrows: the rows of the box certificates (proofs/keyflow/nodes), derived on the chart of a search tree from my own cases.

Written for this review from paper sections 10-12 and the description of the file format; no repository code.  What is accepted, and
why it is positive, is proved in ROWS.tex (numbers in brackets).  X_t: triple point, T_X = Q(X, X), w_X = +1 outside, -1 inside.
  linear forms in the ten coefficients of Q (only as factors of P and D):
     s X            w_X T_X > 0
     l X Y s        s Q(X, Y) > 0 when the case knows this sign: a row of the case, the line of a crossing pair, or the order
     D r m r' m'    (m r + m' r') / (common powers of the x_e, common integer) > 0;  r, r': linear forms s, l, D in reduced form,
                    m, m' polynomials in x with positive coefficients
  quadratic rows:
     P f g          f g > 0 for two linear forms
     C X Y          Q(X, Y)^2 - T_X T_Y > 0;  X != Y, the plane of X and Y contains a vector with Q < 0
     N X Y          T_X T_Y - Q(X, Y)^2 > 0;  X != Y on the line of a pair that does not cross
     F X U a V b    ab (Q(U, X) Q(X, V) - T_X Q(U, V)) > 0;  X outside, aU and bV project along X into one nappe
     V U X Y s      Q(U, v)^2 - T_U Q(v, v) >= 0 with v = X + sY;  U inside                                        (not strict)
     Q2 U v w       weight * (Q(U, v)^2 - T_U Q(v, v)) >= 0, v a vector of Laurent polynomials in x;  U inside      (not strict)
All rows are reduced: divided by the common powers of the x_e and by the common integer factor (except Q2, whose weight is given).

Polynomials in x = (x_0, x_1, x_2): dicts {code: int}, code = i + 1024 j + 1048576 k for x_0^i x_1^j x_2^k (exponents may be < 0)."""
import sys, os, itertools
from math import gcd
from fractions import Fraction
BOX = os.path.dirname(os.path.abspath(__file__)); TOOLS = os.path.join(os.path.dirname(BOX), 'tangent_collapse'); sys.path.insert(0, TOOLS)
import frame as FR, cases as CS, arr, tanchk as TK

Bad = TK.Bad
B1, B2 = 1 << 10, 1 << 20
TRI = FR.TRI


def enc(i, j, k): return i + j * B1 + k * B2


def dec(c):
    i = ((c + 512) & 1023) - 512; c = (c - i) >> 10; j = ((c + 512) & 1023) - 512; return i, j, (c - j) >> 10


def pmul(p, q):
    r = {}
    if len(p) > len(q): p, q = q, p
    for a, u in p.items():
        for b, v in q.items(): r[a + b] = r.get(a + b, 0) + u * v
    return r


def padd_to(r, p, f=1):
    for a, u in p.items(): r[a] = r.get(a, 0) + f * u


def clean(row):
    """a row {unknown: poly} without zeros"""
    out = {}
    for u, p in row.items():
        q = {a: c for a, c in p.items() if c}
        if q: out[u] = q
    return out


# ---------------------------------------------------------------- the 14 search trees
def search_tree(v, lo=0, hi=4):
    """the search tree of the pairwise different numbers v[lo:hi]: (position of the largest, tree of its left, tree of its right)"""
    if lo == hi: return None
    r = max(range(lo, hi), key=lambda t: v[t]); return (r, search_tree(v, lo, r), search_tree(v, r + 1, hi))


def tree_key(t): return () if t is None else (t[0], tree_key(t[1]), tree_key(t[2]))


# every order type of four different gaps gives a tree of this list; the file lists the trees by root, then left, then right subtree
TREES = sorted({search_tree(p) for p in itertools.permutations(range(4))}, key=tree_key)
assert len(TREES) == 14


def paths(t):
    """for each gap the set of edges between the root and its node; an edge has the number of its lower node in preorder (left first)"""
    out = {}; count = [0]
    def walk(node, up):
        out[node[0]] = up
        for ch in node[1:]:
            if ch is not None: e = count[0]; count[0] += 1; walk(ch, up + (e,))
    walk(t, ()); assert count[0] == 3; return tuple(out[i] for i in range(4))


def x_of_g(t, g):
    """the coordinates x of a point with different gaps g on the chart of its tree (exact)"""
    x = [None] * 3; count = [0]
    def walk(node):
        for ch in node[1:]:
            if ch is not None: e = count[0]; count[0] += 1; x[e] = Fraction(g[ch[0]]) / Fraction(g[node[0]]); walk(ch)
    walk(t); return tuple(x)


def g_of_x(P, x):
    out = []
    for i in range(4):
        v = Fraction(1)
        for e in P[i]: v *= x[e]
        out.append(v)
    return tuple(out)


# ---------------------------------------------------------------- rows on a chart
QP = [(a, b) for a in range(4) for b in range(a, 4)]                        # the ten coefficients of Q
QQ = {}                                                                     # the 55 products of two of them
for _m in range(10):
    for _n in range(_m, 10): QQ[_m, _n] = QQ[_n, _m] = len(set(QQ.values()))
QQN = [None] * 55
for (_m, _n), _u in QQ.items():
    if _m <= _n: QQN[_u] = (_m, _n)
assert all(QQN) and len(set(QQN)) == 55


def product(F, G, f=1, out=None):
    """f F G for two linear forms {n: poly} -> {number of the product: poly}"""
    out = {} if out is None else out
    for m, p in F.items():
        for n, q in G.items(): padd_to(out.setdefault(QQ[m, n], {}), pmul(p, q), f)
    return out


def bilin(X, Y):
    """Q(X, Y) as {n: poly} for two vectors of polynomials"""
    out = {}
    for n, (a, b) in enumerate(QP):
        r = pmul(X[a], Y[b])
        if a != b: padd_to(r, pmul(X[b], Y[a]))
        r = {k: c for k, c in r.items() if c}
        if r: out[n] = r
    return out


def reduce(row):
    """(row without common powers of the x_e and without a common integer factor, highest exponents, the removed powers, the factor)"""
    row = clean(row)
    if not row: raise Bad('a row that is identically 0')
    E = [dec(a) for p in row.values() for a in p]; lo = tuple(min(e[i] for e in E) for i in range(3)); hi = tuple(max(e[i] for e in E) - lo[i] for i in range(3))
    d = 0
    for p in row.values():
        for c in p.values(): d = gcd(d, c)
    s = enc(*lo); return {u: {a - s: c // d for a, c in p.items()} for u, p in row.items()}, hi, lo, d


class ChartRows:
    """the rows of one case (tanchk.Case: sides, future signs, known signs, order) on the chart with the given paths"""
    def __init__(s, case, P):
        s.case = case; s.P = P; s.cache = {}; s.lcache = {}; s.gram = {}
        s.X = {t: [s.subst(p) for p in case.X[t]] for t in TRI}

    def subst(s, p):
        """a polynomial in the gaps with g_i = product of the x_e on the path of i"""
        out = {}
        for e, c in p.items():
            x = [0, 0, 0]
            for i in range(4):
                for k in s.P[i]: x[k] += e[i]
            a = enc(*x); out[a] = out.get(a, 0) + c
        return {a: c for a, c in out.items() if c}

    def q(s, a, b):
        k = (a, b) if a <= b else (b, a)
        if k not in s.gram: s.gram[k] = bilin(s.X[k[0]], s.X[k[1]])
        return s.gram[k]

    # ---- linear forms: (reduced form, degrees)
    def lin(s, f):
        if f in s.lcache: return s.lcache[f]
        k = f[0]; C = s.case
        if k == 's':
            w = C.side[f[1]]; out = {n: {a: w * c for a, c in p.items()} for n, p in s.q(f[1], f[1]).items()}
        elif k == 'l':
            _, a, b, sg = f
            if a == b or sg not in (1, -1) or not C.known(a, b, sg, order=True): raise Bad('the sign of Q(X, Y) is not known')
            out = {n: {e: sg * c for e, c in p.items()} for n, p in s.q(a, b).items()}
        elif k == 'D':
            _, r1, m1, r2, m2 = f; out = {}
            for r, m in ((r1, m1), (r2, m2)):
                if r[0] not in ('s', 'l', 'D'): raise Bad('D: only linear forms are accepted')
                if not m or any(c <= 0 or min(e) < 0 for e, c in m) or len({e for e, _ in m}) != len(m): raise Bad('D: a coefficient that is not positive')
                M = {enc(*e): c for e, c in m}
                for n, p in s.lin(r)[0].items(): padd_to(out.setdefault(n, {}), pmul(p, M))
        else: raise Bad('no linear form')
        R, hi, lo, d = reduce(out); s.lcache[f] = R, hi; return s.lcache[f]

    # ---- quadratic rows
    def square_gap(s, U, v):
        """Q(U, v)^2 - Q(U, U) Q(v, v) for a vector v of (Laurent) polynomials"""
        if s.case.side[U] != -1: raise Bad('the first point is not inside')
        f = bilin(s.X[U], v); out = product(f, f); return product(s.q(U, U), bilin(v, v), -1, out)

    def row(s, r):
        """(reduced row {number of the product: poly}, highest exponents, strict)"""
        if r in s.cache: return s.cache[r]
        k = r[0]; C = s.case; strict = True
        if k == 'P': out = product(s.lin(r[1])[0], s.lin(r[2])[0])
        elif k in ('C', 'N'):
            _, a, b = r
            if a == b: raise Bad('C or N with one point')
            if k == 'C' and not (C.side[a] == -1 or C.side[b] == -1 or C.on_cross(a, b) or C.compared(a, b)): raise Bad('C: no vector with Q < 0 is known in the plane of X and Y')
            if k == 'N' and not C.on_non(a, b): raise Bad('N: not on the line of a pair that does not cross')
            z = 1 if k == 'C' else -1; out = product(s.q(a, b), s.q(a, b), z); product(s.q(a, a), s.q(b, b), -z, out)
        elif k == 'F':
            _, x, u, a, v, b = r
            if C.side[x] != 1 or a not in (1, -1) or b not in (1, -1) or x in (u, v): raise Bad('F: bad points')
            if not any(C.fut_proj(x, u, z * a) and C.fut_proj(x, v, z * b) for z in (1, -1)): raise Bad('F: the projections are not known to lie in one nappe')
            out = product(s.q(u, x), s.q(x, v), a * b); product(s.q(x, x), s.q(u, v), -a * b, out)
        elif k == 'V':
            _, u, x, y, sg = r
            if sg not in (1, -1): raise Bad('V: bad sign')
            v = []
            for p, q in zip(s.X[x], s.X[y]): z = dict(p); padd_to(z, q, sg); v.append({a: c for a, c in z.items() if c})
            out = s.square_gap(u, v); strict = False
        else: raise Bad(f'row kind {k} is not accepted on a box')
        R, hi, lo, d = reduce(out); s.cache[r] = R, hi, strict; return s.cache[r]


# ---------------------------------------------------------------- the names of the rows in the files
def T(x):
    t = tuple(int(c) for c in x)
    if t not in FR.TRI: raise Bad('bad triple point')
    return t


def ints(v, n, lo=None):
    v = tuple(v)
    if len(v) != n or any(type(z) is not int or (lo is not None and z < lo) for z in v): raise Bad('bad integers')
    return v


def name(r):
    k = r[0]; n = len(r)
    if k == 's' and n == 2: return ('s', T(r[1]))
    if k == 'l' and n == 4: return ('l', T(r[1]), T(r[2]), r[3])
    if k == 'D' and n == 5: return ('D', name(r[1]), tuple((ints(e, 3, 0), ints([c], 1, 1)[0]) for e, c in r[2]), name(r[3]), tuple((ints(e, 3, 0), ints([c], 1, 1)[0]) for e, c in r[4]))
    if k == 'P' and n == 3: return ('P', name(r[1]), name(r[2]))
    if k in ('C', 'N') and n == 3: return (k, T(r[1]), T(r[2]))
    if k == 'F' and n == 6: return ('F', T(r[1]), T(r[2]), r[3], T(r[4]), r[5])
    if k == 'V' and n == 5: return ('V', T(r[1]), T(r[2]), T(r[3]), r[4])
    if k == 'Q2' and n == 4:
        v = tuple((ints([a], 1, 0)[0], ints(s, 3), ints(d, 3, 0), tuple((ints(j, 3, 0), ints([c], 1)[0]) for j, c in L)) for a, s, d, L in r[2]); w = tuple(ints(z, 2, 0) for z in r[3])
        if not v or len(w) != 3 or len({z[0] for z in v}) != len(v) or any(a > 3 or not L or any(y > z for j, _ in L for y, z in zip(j, d)) for a, _, d, L in v): raise Bad('bad Q2 row')
        return ('Q2', T(r[1]), v, w)
    raise Bad(f'row kind {k} not accepted')


def flip(r):
    """the same row in the mirror case, where plane 5 is written with the opposite sign: X_t changes its sign when 5 is in t"""
    k = r[0]; z = lambda *t: (-1) ** sum(5 in x for x in t)
    if k == 'l': return ('l', r[1], r[2], r[3] * z(r[1], r[2]))
    if k == 'P': return ('P', flip(r[1]), flip(r[2]))
    if k == 'D': return ('D', flip(r[1]), r[2], flip(r[3]), r[4])
    if k == 'F': return ('F', r[1], r[2], r[3] * z(r[2]), r[4], r[5] * z(r[4]))
    if k == 'V': return ('V', r[1], r[2], r[3], r[4] * z(r[2], r[3]))
    return r                                                                # s, C, N: even in every point;  Q2: even in U, v is given by its coordinates


# ---------------------------------------------------------------- weights and columns on a box
class BoxFrame:
    """a box lo_e < x_e < hi_e with cleared denominators: h_e = H_e - d_e x_e, l_e = d_e x_e - L_e, both > 0 inside"""
    def __init__(s, box):
        s.box = box; s.den = [(lo.denominator * hi.denominator) // gcd(lo.denominator, hi.denominator) for lo, hi in box]
        s.L = [int(lo * d) for (lo, hi), d in zip(box, s.den)]; s.H = [int(hi * d) for (lo, hi), d in zip(box, s.den)]; s.W = {}

    def weight(s, a, b):
        """prod_e h_e^a_e l_e^b_e as a polynomial"""
        if (a, b) not in s.W:
            f = {0: 1}
            for e in range(3):
                x = (1, B1, B2)[e]
                for q in [{0: s.H[e], x: -s.den[e]}] * a[e] + [{0: -s.L[e], x: s.den[e]}] * b[e]: f = pmul(f, {k: c for k, c in q.items() if c})
            s.W[a, b] = {k: c for k, c in f.items() if c}
        return s.W[a, b]

    def q2(s, R, r):
        """the row Q2 with its weight, not reduced"""
        _, U, comp, w = r; v = [{} for _ in range(4)]
        for a, sh, d, L in comp:
            f = {}
            for j, c in L: padd_to(f, s.weight(tuple(y - z for y, z in zip(d, j)), j), c)
            z = enc(*sh); v[a] = {k - z: c for k, c in f.items() if c}
        W = s.weight(tuple(z[0] for z in w), tuple(z[1] for z in w)); return clean({u: pmul(p, W) for u, p in clean(R.square_gap(U, v)).items()})
