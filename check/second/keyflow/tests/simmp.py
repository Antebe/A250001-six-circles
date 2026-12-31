"""simmp.py -- the same geometry as sim.py, with exact rational coefficients of the event polynomials (the drawings are
binary fractions) and positions evaluated in mpmath with many digits.  Used where float64 is not reliable."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import itertools
from fractions import Fraction as Fr
import mpmath as mp
import kf

PAIRS, TRI, SUB = kf.PAIRS, kf.TRI, kf.SUB
mp.mp.dps = 80


def fdet(M):
    n = len(M)
    if n == 1: return M[0][0]
    if n == 2: return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return sum((-1) ** j * M[0][j] * fdet([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(n) if M[0][j] != 0)


def cof3(a, b, c):
    out = []
    for j in range(4):
        m = [[r[k] for k in range(4) if k != j] for r in (a, b, c)]
        out.append((-1) ** (j + 3) * fdet(m))
    return out


E4 = [[int(i == j) for j in range(4)] for i in range(4)]
def dot(x, y): return sum(p * q for p, q in zip(x, y))
def qf(G, x, y): return sum(x[i] * G[i][j] * y[j] for i in range(4) for j in range(4) if G[i][j] != 0)


def line_basis(hi, hj):
    vs = [v for v in (cof3(hi, hj, e) for e in E4) if any(x != 0 for x in v)]
    u = vs[0]
    for w in vs[1:]:
        if any(u[p] * w[q] - u[q] * w[p] != 0 for p in range(4) for q in range(4)): return u, w
    raise ValueError


def plane_basis(h):
    vs = [cof3(h, E4[i], E4[j]) for i, j in itertools.combinations(range(4), 2)]
    if not all(isinstance(x, (int, Fr)) for x in h):
        # numeric: the three candidates with the largest Gram determinant
        best = None
        for T in itertools.combinations(vs, 3):
            g = mp.det(mp.matrix([[dot(x, y) for y in T] for x in T]))
            if best is None or g > best[0]: best = (g, list(T))
        return best[1]
    B = []
    for v in vs:
        if not any(x != 0 for x in v): continue
        M = B + [v]
        # rank test
        if rank(M) == len(M): B = M
        if len(B) == 3: return B
    raise ValueError


def rank(M):
    M = [list(map(Fr, r)) for r in M]; r = 0; cols = len(M[0])
    for c in range(cols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def finv(G):
    n = 4; M = [list(map(Fr, G[i])) + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0); M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [x / pv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return [r[n:] for r in M]


# polynomials in t: lists of Fractions, lowest first
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def pmul(p, q):
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0: continue
        for j, b in enumerate(q): r[i + j] += a * b
    return r
def pdet(M):
    n = len(M)
    if n == 1: return M[0][0]
    out = [Fr(0)]
    for j in range(n):
        if all(x == 0 for x in M[0][j]): continue
        sub = [r[:j] + r[j + 1:] for r in M[1:]]
        t = pmul(M[0][j], pdet(sub))
        out = padd(out, t if j % 2 == 0 else [-x for x in t])
    return out


class Drawing:
    def __init__(s, circles):
        s.H = [[Fr(-2) * Fr(u), Fr(-2) * Fr(v), Fr(1), Fr(u) * Fr(u) + Fr(v) * Fr(v) - Fr(r) * Fr(r)] for u, v, r in circles]
        s.G = [[Fr(1), 0, 0, 0], [0, Fr(1), 0, 0], [0, 0, 0, Fr(-1, 2)], [0, 0, Fr(-1, 2), 0]]
        s.G = [[Fr(x) for x in r] for r in s.G]
        s.e = [Fr(0), Fr(0), Fr(1), Fr(1)]


def functions(Dr, p, keep=()):
    """exact coefficient lists of all event polynomials of the pencil p from the drawing Dr (rational G, H)"""
    a, b, D = p; sg = 1 if D in (0, 2) else -1; G, H = Dr.G, Dr.H; out = []
    if D < 2:
        F = [[Fr(sg, 2) * (H[a][i] * H[b][j] + H[b][i] * H[a][j]) for j in range(4)] for i in range(4)]
        for R in TRI:
            if R in keep: continue
            X = cof3(*[H[c] for c in R]); out.append((('tri', R), [qf(G, X, X), qf(F, X, X)]))
        for i, j in PAIRS:
            u, w = line_basis(H[i], H[j])
            A0, A1, B0, B1, C0, C1 = qf(G, u, u), qf(F, u, u), qf(G, u, w), qf(F, u, w), qf(G, w, w), qf(F, w, w)
            out.append((('pair', (i, j)), [B0 * B0 - A0 * C0, 2 * B0 * B1 - A0 * C1 - A1 * C0, B1 * B1 - A1 * C1]))
        Mt = [[[G[i][j], F[i][j]] for j in range(4)] for i in range(4)]
        out.append((('det',), pdet(Mt)))
        for c in range(6):
            Bc = plane_basis(H[c])
            M3 = [[[qf(G, x, y), qf(F, x, y)] for y in Bc] for x in Bc]
            out.append((('plane', c), pdet(M3)))
    else:
        Gi = finv(G); h0 = H[b]; h1 = [sg * x for x in H[a]]; q = lambda x, y: qf(Gi, x, y)
        for R in TRI:
            if b not in R or a in R or R in keep: continue
            o = [c for c in R if c != b]
            X0 = cof3(h0, H[o[0]], H[o[1]]); X1 = cof3(h1, H[o[0]], H[o[1]])
            out.append((('tri', R), [qf(G, X0, X0), 2 * qf(G, X0, X1), qf(G, X1, X1)]))
        for d in range(6):
            if d in (a, b): continue
            hd = H[d]; dd = q(hd, hd); p0, p1, p2 = q(h0, h0), 2 * q(h0, h1), q(h1, h1); r0, r1 = q(h0, hd), q(h1, hd)
            out.append((('pair', tuple(sorted((b, d)))), [p0 * dd - r0 * r0, p1 * dd - 2 * r0 * r1, p2 * dd - r1 * r1]))
        for R in itertools.combinations([c for c in range(6) if c not in (a, b)], 3):
            S = tuple(sorted((b,) + R)); M = [H[c] for c in R]
            out.append((('minor', S), [fdet([h0] + M), fdet([h1] + M)]))
        out.append((('plane', b), [q(h0, h0), 2 * q(h0, h1), q(h1, h1)]))
    return out


def roots_of(c):
    """positive real roots (mpf) of the exact polynomial c (Fractions, lowest first)"""
    c = list(c)
    while c and c[-1] == 0: c.pop()
    if len(c) <= 1: return []
    if all(x == 0 for x in c[1:]): return []
    # exact: remove the factor t^k
    while c[0] == 0: c = c[1:]
    if len(c) <= 1: return []
    co = [mp.mpf(x.numerator) / x.denominator for x in c[::-1]]
    try: r = mp.polyroots(co, maxsteps=200, extraprec=200)
    except mp.libmp.NoConvergence: r = mp.polyroots(co, maxsteps=2000, extraprec=800)
    out = []
    for z in (r if isinstance(r, list) else [r]):
        z = mp.mpc(z)
        if abs(z.imag) < mp.mpf(10) ** (-50) * max(1, abs(z.real)) and z.real > 0: out.append(z.real)
    return sorted(out)


def all_roots(Dr, p, keep=()):
    out = []
    for name, c in functions(Dr, p, keep):
        for r in roots_of(c): out.append((r, name))
    out.sort(key=lambda x: x[0])
    return out


class MPos:
    """a position in mpmath: G (4x4), H (6x4), e future timelike"""
    def __init__(s, G, H, e):
        s.G = [[mp.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else mp.mpf(x) for x in r] for r in G]
        s.H = [[mp.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else mp.mpf(x) for x in r] for r in H]
        s.e = [mp.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else mp.mpf(x) for x in e]
        assert qf(s.G, s.e, s.e) < 0

    def Gi(s):
        M = mp.matrix(s.G); return (M ** -1).tolist()

    def arrangement(s):
        n = 6; G, H, e = s.G, s.H, s.e; sep = []; pts = {}
        for i, j in PAIRS:
            u, w = line_basis(H[i], H[j])
            A, B, C = qf(G, u, u), qf(G, u, w), qf(G, w, w); disc = B * B - A * C; sep.append(abs(disc))
            if disc <= 0: continue
            P = []
            for sgn in (1, -1):
                if abs(A) > abs(C): x, y = (-B + sgn * mp.sqrt(disc)) / A, 1
                else: x, y = 1, (-B + sgn * mp.sqrt(disc)) / C
                v = [x * u[k] + y * w[k] for k in range(4)]; nv = mp.sqrt(sum(t * t for t in v)); v = [t / nv for t in v]
                if qf(G, v, e) > 0: v = [-t for t in v]
                P.append(v)
            pts[i, j] = P
        Gi = s.Gi(); seq = {}; ins = {}
        for c in range(n):
            nvec = [sum(Gi[i][j] * H[c][j] for j in range(4)) for i in range(4)]   # Q(nvec, y) = h_c(y)
            qn = dot(H[c], nvec)
            if qn <= 0: return None, ('plane', c)
            he = dot(H[c], e); ec = [e[k] - he / qn * nvec[k] for k in range(4)]
            f3 = [x / mp.sqrt(-qf(G, ec, ec)) for x in ec]
            Bc = plane_basis(H[c]); Bc = [[mp.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else mp.mpf(x) for x in v] for v in Bc]
            vs = []
            for v in Bc:
                w = [v[k] + qf(G, v, f3) * f3[k] for k in range(4)]                # Q-orthogonal to f3 (Q(f3,f3) = -1)
                for g in vs: w = [w[k] - qf(G, w, g) * g[k] for k in range(4)]
                nn = qf(G, w, w)
                if nn > mp.mpf(10) ** (-40): vs.append([x / mp.sqrt(nn) for x in w])
                if len(vs) == 2: break
            f1, f2 = vs
            x0 = [f1[k] + f3[k] for k in range(4)]; nu = [-x for x in nvec]
            o = mp.det(mp.matrix([x0, f2, nu, e]))
            pos_dir = 1 if o < 0 else -1
            items = []
            for d in range(n):
                if d == c: continue
                key = (min(c, d), max(c, d))
                if key not in pts: continue
                for x in pts[key]:
                    al, be = qf(G, x, f1), qf(G, x, f2); th = mp.atan2(be, al)
                    tp = [pos_dir * (-mp.sin(th) * f1[k] + mp.cos(th) * f2[k]) for k in range(4)]
                    v = dot(H[d], tp); items.append((pos_dir * th, d, 1 if v < 0 else 0, abs(v)))
            items.sort(key=lambda t: t[0])
            if len(items) > 1:
                ang = [t for t, _, _, _ in items]
                gaps = [(ang[(k + 1) % len(ang)] - ang[k]) % (2 * mp.pi) for k in range(len(ang))]
                sep.append(min(gaps)); sep.append(min(it[3] for it in items))
            seq[c] = [(d, e_) for _, d, e_, _ in items]
            for d in range(n):
                if d != c and (min(c, d), max(c, d)) not in pts:
                    v = dot(H[d], x0); ins[(c, d)] = 1 if v < 0 else 0; sep.append(abs(v))
        for c in range(n):
            for d, e_ in seq[c]:
                if seq[d].count((c, 1 - e_)) != 1: return None, ('crossing', c, d)
        return kf.LA(seq, ins), min(sep)

    def key(s):
        m = [mp.det(mp.matrix([s.H[c] for c in S])) for S in SUB]
        return kf.norm([1 if x > 0 else -1 for x in m]), min(abs(x) for x in m)


def position(Dr, p, t, ea=None):
    """the position of the pencil p at time t (mpf), from the rational drawing Dr"""
    a, b, D = p; sg = 1 if D in (0, 2) else -1
    G = [[mp.mpf(x.numerator) / x.denominator for x in r] for r in Dr.G]; H = [[mp.mpf(x.numerator) / x.denominator for x in r] for r in Dr.H]
    if D < 2:
        G = [[G[i][j] + sg * t * (H[a][i] * H[b][j] + H[b][i] * H[a][j]) / 2 for j in range(4)] for i in range(4)]
        e = ea
    else:
        H = [list(r) for r in H]; H[b] = [H[b][k] + sg * t * H[a][k] for k in range(4)]
        e = [mp.mpf(x.numerator) / x.denominator for x in Dr.e]
    return MPos(G, H, e)


def future_on_a(Dr, a):
    """a future timelike vector built from two points of circle a (they stay on the sphere in the pencils of a)"""
    P = MPos(Dr.G, Dr.H, Dr.e); G, H, e = P.G, P.H, P.e
    Gi = P.Gi(); nvec = [sum(Gi[i][j] * H[a][j] for j in range(4)) for i in range(4)]; qn = dot(H[a], nvec)
    he = dot(H[a], e); ec = [e[k] - he / qn * nvec[k] for k in range(4)]
    f3 = [x / mp.sqrt(-qf(G, ec, ec)) for x in ec]
    return [2 * x for x in f3]          # (f1 + f3) + (-f1 + f3)
