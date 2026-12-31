"""realgeo.py -- real positions with exact triple points and contacts, and certified geometry.
A real position is an alg.Pos over the rationals with a future vector e, B(e, e) < 0.  Every sign is decided exactly (rational numbers)
or with balls (python-flint arb); a sign that is not certain raises Unsure and the precision is doubled.

rational_position(Z, W, rnd): six circles on the unit sphere, moved by Newton steps until the conditions hold, then rounded to small
fractions, and Q solved exactly from the |Z| + 2|W| linear conditions: Q(X_z, X_z) = 0 and the double zeros T_w are exact.
arrangement(P, e): the labelled arrangement (kf.LA) with the disc h_c < 0 on the left."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import itertools, math, random
import numpy as np
from flint import fmpq, arb, ctx
import alg, states as S
from alg import QField, Pos, bil, dot, PAIRS, TRI, QUAD, det4

K = QField()
J = np.diag([1.0, 1.0, 1.0, -1.0])


class Unsure(Exception): pass


def sgn(x):
    if isinstance(x, fmpq): return (x > 0) - (x < 0)
    if x > 0: return 1
    if x < 0: return -1
    raise Unsure


def a_(x): return arb(x)                                             # fmpq -> ball


# ------------------------------------------------------------------ making positions

def fX(H, z):
    """the common point of three planes (floats), future"""
    M = H[list(z)]; x = np.array([(-1) ** j * np.linalg.det(np.delete(M, j, axis=1)) for j in range(4)]); return x


def residual(H, Z, W):
    """normalized planes (n, -h) with |n|^2 - h^2 = 1"""
    out = []
    for z in Z: x = fX(H, z); out.append((x @ J @ x) / (x @ x))
    for c, d in W: g = H[c] @ J @ H[d]; out.append(abs(g) - 1.0)
    return np.array(out)


def newton(Z, W, rnd, steps=40, spread=0.8):
    """six circles with the conditions (float), or None"""
    def rand_plane():
        n = np.array([rnd.gauss(0, 1) for _ in range(3)]); n /= np.linalg.norm(n); s = math.sin(rnd.uniform(-spread, spread)); return np.array([*n, -s]) / math.sqrt(1 - s * s)
    H = np.array([rand_plane() for _ in range(6)]); norm = lambda H: H / np.sqrt(np.abs(np.einsum('ij,jk,ik->i', H, J, H)))[:, None]
    n = len(Z) + len(W)
    if n == 0: return H
    for _ in range(steps):
        r = residual(H, Z, W)
        if not np.all(np.isfinite(r)): return None
        if np.max(np.abs(r)) < 1e-13: break
        D = np.zeros((n, 24)); e = 1e-6
        for i in range(24):
            H2 = H.copy(); H2.flat[i] += e; H1 = H.copy(); H1.flat[i] -= e; D[:, i] = (residual(norm(H2), Z, W) - residual(norm(H1), Z, W)) / (2 * e)
        step = np.linalg.lstsq(D, -r, rcond=None)[0]; m = np.max(np.abs(step))
        if m > 0.5: step *= 0.5 / m
        H = H + step.reshape(6, 4)
        if np.any(np.einsum('ij,jk,ik->i', H, J, H) < 0.05): return None
        H = norm(H)
    return H if np.max(np.abs(residual(H, Z, W))) < 1e-10 else None


def exact(H, Z, W, den):
    """the rational position near the float position H: planes with denominator den, T_w a point of the line, Q from the linear conditions"""
    q = lambda x: fmpq(int(round(float(x) * den)), den); G = [[q(x) for x in h] for h in H]; P = Pos(K, G, None)
    if not alg.general(P): return None
    for w in W:
        u, v = P.line(w); fu, fv = np.array([float(x.p) / float(x.q) for x in u]), np.array([float(x.p) / float(x.q) for x in v])
        A, B, C = fu @ J @ fu, fu @ J @ fv, fv @ J @ fv; x, y = (-B, A) if abs(A) > abs(C) else (C, -B); m = max(abs(x), abs(y)); a, b = q(x / m), q(y / m); P._T[w] = [a * s + b * t for s, t in zip(u, v)]
    R = alg.linear(P, Z, W); red, piv = alg.rref(R) if R else ([], [])
    if len(piv) < len(R): return None
    base = [fmpq(int(i == j and (1 if i < 3 else -1))) for i, j in alg.MON]; free = [c for c in range(10) if c not in piv]; sol = list(base)
    for row, c in zip(red, piv): sol[c] = -sum((row[f] * base[f] for f in free), fmpq(0))
    return Pos(K, G, alg.matrix(sol))


def well(P):
    """signature (3, 1) with the future vector near (0, 0, 0, 1), all six circles real"""
    B = np.array([[float(x.p) / float(x.q) for x in r] for r in P.B])
    if not np.all(np.isfinite(B)): return None
    ev, U = np.linalg.eigh(B)
    if not (ev[0] < -1e-3 and ev[1] > 1e-3): return None
    e = U[:, 0] * (1 if U[3, 0] > 0 else -1); e = [fmpq(int(round(float(x) * 1000)), 1000) for x in e]
    if not bil(P.B, e, e) < 0 or not det4(P.B) < 0: return None
    A = alg.adj(P.B)                                                          # Q*(c, c) > 0 iff c adj c < 0 (det < 0)
    return e if all(bil(A, h, h) < 0 for h in P.H) else None


def rational_position(Z, W, rnd, tries=300, den=200, spread=0.8):
    for _ in range(tries):
        H = newton(Z, W, rnd, spread=spread)
        if H is None: continue
        P = exact(H, Z, W, den)
        if P is None: continue
        e = well(P)
        if e is None: continue
        try:
            if alg.on_C(P, Z, W) and alg.smooth(P, Z, W) and alg.tied(P, Z, W): return P, e
        except alg.Refuse: pass
    return None


# ------------------------------------------------------------------ certified geometry

def crossing_points(P, e, c, d):
    """the two crossings of the circles c, d as future vectors (balls), or None"""
    u, v = P.line((c, d)); A, B, C = bil(P.B, u, u), bil(P.B, u, v), bil(P.B, v, v)
    if A == 0: u = [x + y for x, y in zip(u, v)]; A, B = bil(P.B, u, u), bil(P.B, u, v)
    if A == 0: u = [x + y for x, y in zip(u, v)]; A, B = bil(P.B, u, u), bil(P.B, u, v)
    D = B * B - A * C
    if D == 0: raise ValueError('a contact')
    if D < 0: return None
    s = a_(D).sqrt(); out = []
    for t in (s, -s):
        x = -a_(B) + t; n = [x * a_(p) + a_(A) * a_(q) for p, q in zip(u, v)]; o = sgn(dot([a_(k) for k in Be(P, e)], n)); out.append([-k for k in n] if o > 0 else n)
    return out


def Be(P, e): return [dot(r, e) for r in P.B]


def arrangement(P, e):
    """kf.LA of a position without coincidences"""
    pts = {w: crossing_points(P, e, *w) for w in PAIRS}; seq, ins = {}, {}; inv = alg.adj(P.B); det = det4(P.B)
    for c in range(6):
        h = P.H[c]; nu = [dot(r, h) / det for r in inv]; k = dot(h, e) / dot(h, nu); ec = [x - k * y for x, y in zip(e, nu)]       # B(nu, x) = h(x)
        basis = alg.kernel([h, Be(P, ec)], 4, K); f1 = basis[0]; m = bil(P.B, basis[1], f1) / bil(P.B, f1, f1); f2 = [x - m * y for x, y in zip(basis[1], f1)]
        l1, l2 = bil(P.B, f1, f1), bil(P.B, f2, f2); assert l1 > 0 and l2 > 0 and bil(P.B, ec, ec) < 0
        o = det4([f1, f2, [-x for x in nu], e]); way = 1 if o < 0 else -1; b1, b2 = [a_(x) for x in Be(P, f1)], [a_(x) for x in Be(P, f2)]; L = []
        for d in range(6):
            w = (min(c, d), max(c, d))
            if d == c or pts[w] is None: continue
            hd = [a_(x) for x in P.H[d]]
            for n in pts[w]:
                x, y = dot(b1, n) / a_(l1), dot(b2, n) / a_(l2); t = [-y * a_(l2) * a_(p) + x * a_(l1) * a_(q) for p, q in zip(f1, f2)]
                L.append((x, y * way, d, 1 if sgn(dot(hd, t)) * way < 0 else 0))
        seq[c] = [(d, en) for _, _, d, en in around(L)]
        x0 = [a_(p) / a_(l1).sqrt() + a_(q) / a_(-bil(P.B, ec, ec)).sqrt() for p, q in zip(f1, ec)]
        for d in range(6):
            if d != c and pts[min(c, d), max(c, d)] is None: ins[c, d] = 1 if sgn(dot([a_(x) for x in P.H[d]], x0)) < 0 else 0
    return S.LA(seq, ins)


def around(L):
    """the points sorted by the angle of (x, y), certified"""
    import functools
    def half(p): return 0 if sgn(p[1]) > 0 else 1
    H = [half(p) for p in L]
    def cmp(i, j):
        if i == j: return 0
        if H[i] != H[j]: return H[i] - H[j]
        return -sgn(L[i][0] * L[j][1] - L[i][1] * L[j][0])
    return [L[i] for i in sorted(range(len(L)), key=functools.cmp_to_key(cmp))]


def precise(f, *a, bits=200):
    """f(*a) with more and more precision until every sign is certain"""
    old = ctx.prec
    try:
        while True:
            ctx.prec = bits
            try: return f(*a)
            except Unsure:
                bits *= 2
                if bits > 20000: raise
    finally: ctx.prec = old


def key(P):
    m = [sgn(det4([P.H[c] for c in s])) for s in QUAD]; return S.kf.norm(m)


def outer(P, e, x, circles):
    """the sides (1: in the disc) of the point x (rational or balls) for the circles not in `circles`"""
    if isinstance(x[0], fmpq): o = -1 if bil(P.B, x, e) > 0 else 1; return {d: 1 if sgn(dot(P.H[d], x)) * o < 0 else 0 for d in range(6) if d not in circles}
    o = -sgn(dot([a_(k) for k in Be(P, e)], x)); return {d: 1 if sgn(dot([a_(k) for k in P.H[d]], x)) * o < 0 else 0 for d in range(6) if d not in circles}


# ------------------------------------------------------------------ resolutions

def resolution(P, Z, W, eps, r):
    """P + r R with sign R(X, X) = eps for the special points: R rational, of about the size of Q"""
    pts = [P.X(z) for z in sorted(Z)] + [P.T(w) for w in sorted(W)]
    if not pts: return P
    F = [np.array([float(v.p) / float(v.q) for v in x]) for x in pts]; F = [x / np.linalg.norm(x) for x in F]
    G = np.array([[(x @ y) ** 2 for y in F] for x in F]); mu = np.linalg.solve(G, np.array(eps, dtype=float)); R = sum(m * np.outer(x, x) for m, x in zip(mu, F)); R = R / np.max(np.abs(R))
    q = [[fmpq(int(round(R[i, j] * 10 ** 6)), 10 ** 6) for j in range(4)] for i in range(4)]
    for x, s in zip(pts, eps):
        if sgn(bil(q, x, x)) != s: raise ValueError('resolution: signs')
    return Pos(K, P.H, [[b + r * c for b, c in zip(u, v)] for u, v in zip(P.B, q)])


# ------------------------------------------------------------------ event times

def positive_roots(f):
    """[(exact or ball, rational?)] of the positive zeros of a polynomial of degree <= 2 with rational coefficients, simple zeros"""
    n = f.degree()
    if n <= 0: return []
    if n == 1: t = -f[0] / f[1]; return [(t, True)] if t > 0 else []
    if n > 2: raise ValueError('degree')
    a, b, c = f[2], f[1], f[0]; D = b * b - 4 * a * c
    if D < 0: return []
    if D == 0: t = -b / (2 * a); return [(t, True)] if t > 0 else []
    s = a_(D).sqrt(); out = []
    for k in (s, -s):
        t = (-a_(b) + k) / a_(2 * a)
        if t.contains(0) if hasattr(t, 'contains') else False: raise Unsure
        if sgn(t) > 0: out.append((t, False))
    return out


def ball(t): return t if isinstance(t, arb) else a_(t)


def less(s, t):
    """s < t for two different event times"""
    if isinstance(s, fmpq) and isinstance(t, fmpq):
        if s == t: raise ValueError('equal times')
        return s < t
    return sgn(ball(s) - ball(t)) < 0


def first_event(T, skip=('plane',)):
    """the smallest positive zero in a table {name: (polynomial, degree)}: (time, name), or None"""
    best = None
    for name, (f, _) in T.items():
        if name[0] in skip: continue
        for t, _ in positive_roots(f):
            if best is None or less(t, best[0]): best = (t, name)
    return best
