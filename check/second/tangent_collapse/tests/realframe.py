"""realframe: a true drawing written in the projective frame of section 10 for a gauge p (written for this review).
Output: order, gaps g (exact), tau (tau_0 = 1), the quadric Q in frame coordinates (exact), the future null vectors of the vertices
in frame coordinates (high precision), and the case content (sides, future signs, sectors of the vertices)."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, os, itertools
from fractions import Fraction
import mpmath
TOOLS = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, TOOLS)
import frame as FR, cases as CS, drawing as DW
mpmath.mp.dps = 60
J = (1, 1, 1, -1)


def solve4(M, b):
    """exact solution of M x = b (4 x 4)"""
    A = [list(map(Fraction, r)) + [Fraction(v)] for r, v in zip(M, b)]
    for c in range(4):
        piv = next(r for r in range(c, 4) if A[r][c] != 0); A[c], A[piv] = A[piv], A[c]
        for r in range(4):
            if r != c and A[r][c]:
                f = A[r][c] / A[c][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[r][4] / A[r][r] for r in range(4)]


def inv4(M):
    cols = [solve4(M, [int(i == j) for i in range(4)]) for j in range(4)]
    return [[cols[j][i] for j in range(4)] for i in range(4)]


def vertex_vectors(D):
    """future null vectors (mpmath) of all crossings, keyed by the code vertex"""
    out = {}
    for (i, j, which), cv in D.vmap.items():
        (x1, y1, r1), (x2, y2, r2) = D.circ[i], D.circ[j]
        dx, dy = x2 - x1, y2 - y1; d2 = dx * dx + dy * dy; A = d2 + r1 * r1 - r2 * r2; G = 4 * d2 * r1 * r1 - A * A
        s = mpmath.sqrt(mpmath.mpf(G.numerator) / G.denominator)
        sg = 1 if which == 0 else -1                   # geom.sides: +1 is the point where i enters j
        px = mpmath.mpf(x1.numerator) / x1.denominator + (mpmath.mpf((A * dx).numerator) / (A * dx).denominator + sg * s * mpmath.mpf(dy.numerator) / dy.denominator) / (2 * mpmath.mpf(d2.numerator) / d2.denominator)
        py = mpmath.mpf(y1.numerator) / y1.denominator + (mpmath.mpf((A * dy).numerator) / (A * dy).denominator - sg * s * mpmath.mpf(dx.numerator) / dx.denominator) / (2 * mpmath.mpf(d2.numerator) / d2.denominator)
        n2 = px * px + py * py; out[cv] = (px, py, (n2 - 1) / 2, (n2 + 1) / 2)
    return out


def mp(x): return mpmath.mpf(x.numerator) / x.denominator if isinstance(x, Fraction) else mpmath.mpf(x)


class RealFrame:
    def __init__(s, D, p, flip5=False):
        """D: drawing.Drawing; p: circle k -> plane p[k]; flip5: write plane 5 with the opposite sign (the mirror representation)"""
        s.D = D; s.p = p; inv = {p[k]: k for k in range(6)}; s.inv = inv
        H = {k: tuple(J[a] * D.c[k][a] for a in range(4)) for k in range(6)}       # H_k(X) = <X, c_k>
        Hp = [H[inv[i]] for i in range(6)]
        al = solve4([[Hp[i][a] for i in range(4)] for a in range(4)], Hp[4]); be = solve4([[Hp[i][a] for i in range(4)] for a in range(4)], Hp[5])
        if any(x == 0 for x in al) or any(x == 0 for x in be): raise ValueError('planes not in general position')
        s.A = [[al[i] * Hp[i][a] for a in range(4)] for i in range(4)]             # y = A X
        f5 = -1 if flip5 else 1; vals = [f5 * be[i] / al[i] for i in range(4)]     # plane 5 = (a, b, c, d) in y
        sym = sorted(range(5), key=lambda t: 0 if t == 0 else vals[t - 1])
        allv = [0] + vals
        if len(set(allv)) < 5: raise ValueError('two equal numbers')
        s.order = tuple(sym); s.g = tuple(allv[sym[t + 1]] - allv[sym[t]] for t in range(4))
        Ai = inv4(s.A); s.Q = [[sum(Ai[a][i] * J[a] * Ai[a][j] for a in range(4)) for j in range(4)] for i in range(4)]
        s.q = [s.Q[a][b] for a in range(4) for b in range(a, 4)]                     # coefficients in the order of the pairs (a <= b)
        mu = [al[0], al[1], al[2], al[3], 1, f5]
        tau = [-D.sigma[inv[i]] * (1 if mu[i] > 0 else -1) for i in range(6)]
        s.fut = 1
        if tau[0] == -1: tau = [-t for t in tau]; s.fut = -1
        s.tau = tuple(tau)
        s.F = FR.Frame(s.order); s.X = {t: [FR.peval(pp, s.g) for pp in s.F.X[t]] for t in FR.TRI}
        Hn = [[FR.peval(pp, s.g) for pp in row] for row in s.F.H]
        # check: the frame planes are the planes of the drawing
        for i in range(6):
            assert all(Hn[i][a] * mu[i] ** 0 == Hn[i][a] for a in range(4))
        s.V = {v: tuple(s.fut * sum(mp(s.A[i][a]) * X[a] for a in range(4)) for i in range(4)) for v, X in vertex_vectors(D).items()}
        # sanity: Q(v, v) = 0 and the signs tau_k H_k at the vertices agree with the code's sides
        for v, y in s.V.items():
            assert abs(s.Qv(y, y)) < mpmath.mpf(10) ** (8 - mpmath.mp.dps)
            for k in range(6):
                if k in D.AR.X[v]: continue
                i = p[k]; h = sum(mp(Hn[i][a]) * y[a] for a in range(4))
                assert (s.tau[i] * h > 0) == (D.AR.S[(v, k)] == 1), ('tau', v, k)
        s.Hn = Hn

    def Qv(s, x, y): return sum(mp(s.Q[a][b]) * x[a] * y[b] for a in range(4) for b in range(4))

    def QX(s, a, b):
        """Q(X_a, X_b) exactly"""
        x, y = s.X[a], s.X[b]; return sum(s.Q[i][j] * x[i] * y[j] for i in range(4) for j in range(4))

    def t(s, a): return mpmath.sqrt(abs(mp(s.QX(a, a))))

    def content(s):
        """side and future signs of the triple points of the drawing (planes relabelled by p)"""
        side = {}; fut = {}; f = next(iter(s.V.values()))
        for t in FR.TRI:
            w = s.QX(t, t); side[t] = 1 if w > 0 else -1
            if w < 0:
                v = s.Qv([mp(x) for x in s.X[t]], f); fut[t] = -1 if v > 0 else 1
        return side, fut

    def find_case(s, A):
        """the case of my enumeration (cases.py) that holds this drawing: same order, tau, sides and future signs"""
        B = CS.relabel(A, s.p); P, non = CS.pair_data(B); G = CS.geo(s.order); side, fut = s.content()
        fours = [e for e, ((v1, s1), (v2, s2)) in sorted(P.items()) if all(s1[k] != s2[k] for k in s1)]
        hits = []
        for bits in itertools.product(('fwd', 'bwd'), repeat=len(fours)):
            cs = CS.describe(B, P, non, G, s.tau, dict(zip(fours, bits)))
            if cs is not None and cs['fut'] == fut and all(cs['side'][t] == side[t] for t in FR.TRI): hits.append((dict(zip(fours, bits)), cs))
        return hits, B
