"""exframe: a stored drawing in the frame of section 10, completely in rational arithmetic (tools/realframe.py uses floating point for the
vertices; its tolerance fails at a few ill-conditioned drawings).  y = A X: Lorentz coordinates X to frame coordinates y.
The chosen nappe: future = fut * A * (nappe with positive last Lorentz coordinate); for an inside point X_t the sign c with c X_t future is
the sign of the last Lorentz coordinate of fut * A^-1 X_t."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import itertools
from fractions import Fraction
import boxrows as BR
from boxrows import CS, FR
import realframe as RF
J = RF.J


class ExFrame:
    def __init__(s, D, p, flip5=False):
        s.D = D; s.p = tuple(p); s.inv = {p[k]: k for k in range(6)}; H = [[J[a] * D.c[s.inv[i]][a] for a in range(4)] for i in range(6)]
        al = RF.solve4([[H[i][a] for i in range(4)] for a in range(4)], H[4]); be = RF.solve4([[H[i][a] for i in range(4)] for a in range(4)], H[5])
        if 0 in al or 0 in be: raise ValueError('planes not in general position')
        s.A = [[al[i] * H[i][a] for a in range(4)] for i in range(4)]; f5 = -1 if flip5 else 1; v = [0] + [f5 * b / a for a, b in zip(al, be)]
        if len(set(v)) < 5: raise ValueError('two equal numbers')
        s.order = tuple(sorted(range(5), key=lambda t: v[t])); s.g = tuple(v[s.order[t + 1]] - v[s.order[t]] for t in range(4)); s.Ai = RF.inv4(s.A)
        s.Q = [[sum(s.Ai[a][i] * J[a] * s.Ai[a][j] for a in range(4)) for j in range(4)] for i in range(4)]; s.q = [s.Q[a][b] for a in range(4) for b in range(a, 4)]
        mu = [*al, 1, f5]; tau = [-D.sigma[s.inv[i]] * (1 if mu[i] > 0 else -1) for i in range(6)]; s.fut = 1
        if tau[0] == -1: tau = [-t for t in tau]; s.fut = -1
        s.tau = tuple(tau); X = FR.Frame(s.order).X; s.X = {t: [FR.peval(q, s.g) for q in X[t]] for t in FR.TRI}

    def QX(s, a, b): return sum(s.Q[i][j] * s.X[a][i] * s.X[b][j] for i in range(4) for j in range(4))

    def content(s):
        side, fut = {}, {}
        for t in FR.TRI:
            w = s.QX(t, t)
            if w == 0: raise ValueError('a triple point on the sphere')
            side[t] = 1 if w > 0 else -1
            if w < 0: z = s.fut * sum(s.Ai[3][i] * s.X[t][i] for i in range(4)); assert z != 0; fut[t] = 1 if z > 0 else -1
        return side, fut

    def find_case(s, A):
        """the cases of my enumeration with this order, tau, sides and future signs"""
        B = CS.relabel(A, s.p); P, non = CS.pair_data(B); G = CS.geo(s.order); side, fut = s.content(); fours = [e for e, ((_, a), (_, b)) in sorted(P.items()) if all(a[k] != b[k] for k in a)]; hits = []
        for bits in itertools.product(('fwd', 'bwd'), repeat=len(fours)):
            cs = CS.describe(B, P, non, G, s.tau, dict(zip(fours, bits)))
            if cs is not None and cs['fut'] == fut and cs['side'] == side: hits.append((dict(zip(fours, bits)), cs))
        return hits, B
