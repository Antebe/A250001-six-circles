"""geom.py -- real positions (Q, six planes) in multiple precision: the labelled arrangement of a drawing, the state of a degenerate position, and the values of the
expressions of facts.py at a position.  Written for this review; no import from the repository or from the other referee.

A position: Q = symmetric 4x4 matrix (list of lists of mpf), H = six rows (h_c(v) = sum H[c][i] v[i] < 0 on the disc of c), e = a future vector with Q(e, e) < 0."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import itertools
import mpmath as mp
from arr import C6, PAIRS, TRIPLES, QUADS, QPOS, Arrangement, State, Bad

mp.mp.dps = 50


def dot(x, y): return sum(a * b for a, b in zip(x, y))
def bil(Q, x, y): return sum(x[i] * Q[i][j] * y[j] for i in range(4) for j in range(4))
def det3(a, b, c): return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])
def minor3(R, j): return det3(*[[r[i] for i in range(4) if i != j] for r in R])
def X(f, g, h):
    """e(X) = det[e, f, g, h]"""
    return [(-1) ** j * minor3((f, g, h), j) for j in range(4)]
def det4(a, b, c, d): return dot(a, X(b, c, d))
def comb(*L): return [sum(s * v[i] for s, v in L) for i in range(4)]
def scale(v): m = max(abs(x) for x in v); return [x / m for x in v]
UNIT = [[mp.mpf(int(i == j)) for j in range(4)] for i in range(4)]


def inverse(Q):
    """the matrix of Q* (up to the positive factor 1 / |det|, with the sign such that Q* has the signature (3, 1))"""
    M = mp.matrix(Q) ** -1
    return [[M[i, j] for j in range(4)] for i in range(4)]


class Pos:
    def __init__(s, Q, H, e):
        s.Q = [[mp.mpf(x) for x in r] for r in Q]; s.H = [[mp.mpf(x) for x in r] for r in H]; s.e = [mp.mpf(x) for x in e]
        if not bil(s.Q, s.e, s.e) < 0: raise Bad('e')
        s.D = inverse(s.Q)

    def future(s, v): return v if bil(s.Q, v, s.e) < 0 else [-x for x in v]

    def line(s, x, y):
        """two vectors that span the line of the planes x, y"""
        L = [X(s.H[x], s.H[y], u) for u in UNIT]; L.sort(key=lambda v: -max(map(abs, v))); a = scale(L[0])
        i = max(range(4), key=lambda i: abs(a[i])); best = max(L[1:], key=lambda v: max(abs(v[j] - v[i] / a[i] * a[j]) for j in range(4)))
        return a, scale([best[j] - best[i] / a[i] * a[j] for j in range(4)])

    def crossings(s, x, y):
        """the two future null vectors on the line of x and y, [] if there are none;  and the discriminant"""
        a, b = s.line(x, y); A, B, C = bil(s.Q, a, a), bil(s.Q, a, b), bil(s.Q, b, b); D = B * B - A * C
        if D <= 0: return [], D
        q = -B - mp.sqrt(D) if B > 0 else -B + mp.sqrt(D)                                          # the zeros of A x^2 + 2 B x y + C y^2:  (q, A) and (C, q)
        return [scale(s.future(comb((q, a), (A, b)))), scale(s.future(comb((C, a), (q, b))))], D

    def frame(s, c):
        """f0 (future, Q = -1), f1, f2 (Q = 1): an orthonormal basis of the plane c with det[f0 + f1, f2, inner normal, e] < 0:  cos t f1 + sin t f2 + f0 runs with the disc of c on the left"""
        n = [dot(r, s.H[c]) for r in s.D]; nn = dot(s.H[c], n)                                  # Q(n, v) = h_c(v)
        if nn <= 0: raise Bad(f'plane {c} does not meet the sphere')
        he = dot(s.H[c], s.e); f0 = comb((1, s.e), (-he / nn, n)); f0 = [x / mp.sqrt(-bil(s.Q, f0, f0)) for x in f0]; B = []
        for u in sorted(UNIT, key=lambda u: -abs(dot(u, u))):
            v = comb((1, u), (-dot(s.H[c], u) / nn, n)); v = comb((1, v), (bil(s.Q, v, f0), f0))
            for g in B: v = comb((1, v), (-bil(s.Q, v, g), g))
            q = bil(s.Q, v, v)
            if q > mp.mpf(10) ** (-mp.mp.dps // 2): B.append([x / mp.sqrt(q) for x in v])
            if len(B) == 2: break
        f1, f2 = B; inner = [-x for x in n]
        if det4(comb((1, f0), (1, f1)), f2, inner, s.e) > 0: f2 = [-x for x in f2]
        return f0, f1, f2

    def arrangement(s):
        """(Arrangement, the smallest separation that was seen)"""
        sep = []; P = {}
        for x, y in PAIRS:
            P[x, y], D = s.crossings(x, y); sep.append(abs(D))
        cyc = {}; ins = {}
        for c in C6:
            f0, f1, f2 = s.frame(c); L = []
            for d in C6:
                if d == c: continue
                for n, v in enumerate(P[min(c, d), max(c, d)]):
                    t = mp.atan2(bil(s.Q, v, f2), bil(s.Q, v, f1)); w = comb((-mp.sin(t), f1), (mp.cos(t), f2)); g = dot(s.H[d], w); sep.append(abs(g) / max(map(abs, s.H[d])))
                    L.append((t, (min(c, d), max(c, d), n), d, 1 if g < 0 else 0))
                if not P[min(c, d), max(c, d)]: g = dot(s.H[d], comb((1, f0), (1, f1))); ins[c, d] = 1 if g < 0 else 0
            L.sort(key=lambda t: t[0])
            if len(L) > 1: sep.append(min((L[(i + 1) % len(L)][0] - L[i][0]) % (2 * mp.pi) for i in range(len(L))))
            cyc[c] = [(v, d, e) for _, v, d, e in L]
        return Arrangement(cyc, ins), min(sep)

    def key(s):
        m = [det4(*[s.H[c] for c in q]) for q in QUADS]; return ''.join('+' if x * m[0] > 0 else '-' for x in m), min(map(abs, m)), (1 if m[0] > 0 else -1)


def double_point(P, w):
    """the point of contact of two circles that touch: the double zero of Q on their line"""
    a, b = P.line(*w); A, B, C = bil(P.Q, a, a), bil(P.Q, a, b), bil(P.Q, b, b)
    return scale(P.future(comb((-B, a), (A, b)) if abs(A) > abs(C) else comb((C, a), (-B, b))))


def solve_least(points, values):
    """the symmetric matrix S of least norm with S(p, p) = value"""
    n = len(points); G = mp.matrix(n, n)
    for i in range(n):
        for j in range(n): G[i, j] = dot(points[i], points[j]) ** 2
    m = mp.lu_solve(G, mp.matrix(values)); return [[sum(m[k] * points[k][i] * points[k][j] for k in range(n)) for j in range(4)] for i in range(4)]


def state_of(P, Z, W, r=None, turn=None, tol=None):
    """the state (A, key, Z, W) that the degenerate position P (with triple points Z and contacts W) realizes, and the vectors of its points.
    A is read from the real drawing with a slightly changed sphere: the points X_z go to the outside (turn[z] = 1) or inside (-1), the T_w to the inside (so the two circles cross)"""
    r = r or mp.mpf(10) ** (-mp.mp.dps // 4); pts = {('Z', z): scale(P.future(X(*[P.H[c] for c in z]))) for z in Z} | {('W', w): double_point(P, w) for w in W}
    names = list(pts); S = solve_least([pts[n] for n in names], [(turn or {}).get(n[1], 1) if n[0] == 'Z' else -1 for n in names]) if names else [[0] * 4] * 4
    R = Pos([[P.Q[i][j] + r * S[i][j] for j in range(4)] for i in range(4)], P.H, P.e); A, sep = R.arrangement(); key, mn, o = P.key()
    if sep < r ** 2 or mn < r: raise Bad('not separated')
    ZZ, WW = [], []
    for kind, L, out in (('Z', Z, ZZ), ('W', W, WW)):
        for t in L:
            side = {d: 1 if dot(P.H[d], pts[kind, t]) < 0 else 0 for d in C6 if d not in t}
            if any(abs(dot(P.H[d], pts[kind, t])) < mp.sqrt(r) for d in side): raise Bad('a circle near a point')
            F = [f for f in A.faces() if len(f[1]) == len(t) and tuple(sorted(c for c, _ in f[1])) == t and all(f[0][d] == v for d, v in side.items())]
            if len(F) > 1:                                                                      # take the small one: its vertices are near the point
                def far(f): return max(max(abs(a - b) for a, b in zip(R.crossings(u[0], u[1])[0][u[2]], pts[kind, t])) for u in f[2])        # u = (c, d, number of the crossing)
                F = [f for f in F if far(f) < r ** mp.mpf('.2')]
            if len(F) != 1: raise Bad(f'{len(F)} faces for {t}')
            out.append((t, F[0][0]))
    return State(A, key, ZZ, WW), pts, o, R


def o1_of(P, S):
    """the sign o' of the position from its definition, for every pair of circles that cross;  they must agree"""
    out = set(); hs = P.H
    for x, y in PAIRS:
        if not S.crossing(x, y): continue
        V, _ = P.crossings(x, y); f0, f1, f2 = P.frame(x); E = L = None
        for v in V:
            t = mp.atan2(bil(P.Q, v, f2), bil(P.Q, v, f1)); g = dot(hs[y], comb((-mp.sin(t), f1), (mp.cos(t), f2)))
            if g < 0: E = v
            else: L = v
        for d in UNIT:
            u = X(hs[x], hs[y], d); w = comb((dot(d, E), L), (-dot(d, L), E)); i = max(range(4), key=lambda i: abs(w[i]))
            if abs(w[i]) > mp.mpf(10) ** -10: out.add(1 if u[i] * w[i] > 0 else -1)
    if len(out) != 1: raise Bad('o1')
    return out.pop()


def second_point(P, S, x, y):
    """the vector of the other crossing of two circles of one z"""
    z, = [z for z in S.z if {x, y} <= set(z)]; v = X(*[P.H[c] for c in z]); V, _ = P.crossings(x, y)
    return max(V, key=lambda u: abs(bil(P.Q, scale(v), u)))


def value(P, pts, ex):
    """the value of an expression of facts.py at the position (o_c = 1), divided by a bound for its size"""
    k = ex[0]; H = P.H; T = lambda t: X(*[H[c] for c in t]); mx = lambda v: max(map(abs, v)); Dm = max(abs(x) for r in P.D for x in r); Qm = max(abs(x) for r in P.Q for x in r)
    if k == 'one': return mp.mpf(1)
    if k == 'det': return det4(*[H[c] for c in ex[1:]]) / mp.fprod(mx(H[c]) for c in ex[1:])
    if k == 'at': return dot(H[ex[2]], pts[ex[1]]) / mx(H[ex[2]]) / mx(pts[ex[1]])
    if k == 'QQ': a, b = T(ex[1]), T(ex[2]); return bil(P.Q, a, b) / mx(a) / mx(b) / Qm
    if k == 'QF': a, b = T(ex[1]), pts[ex[2]]; return bil(P.Q, a, b) / mx(a) / mx(b) / Qm
    d = lambda x, y: bil(P.D, H[x], H[y]) / mx(H[x]) / mx(H[y]) / Dm
    if k == 'dual': return d(ex[1], ex[2])
    if k == 'disc': x, y = ex[1:]; return d(x, x) * d(y, y) - d(x, y) ** 2
    if k == 'ord':
        N = X(*[pts[p] for p in ex[2:]]); h = H[ex[1]]; i = max(range(4), key=lambda i: abs(h[i])); lam = N[i] / h[i]              # det[v, a, b, c] = v . X(a, b, c)
        if any(abs(N[j] - lam * h[j]) > mp.mpf(10) ** (-mp.mp.dps // 3) for j in range(4)): raise Bad('three points not on the circle')
        return lam
    raise Bad(k)
