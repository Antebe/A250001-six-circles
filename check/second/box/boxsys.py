"""boxsys: the linear system of a leaf.  The identity  sum m (h^(D - n - j) l^j) row(x) = 0  is a polynomial identity in x with exponents
between 0 and D_e in x_e, so it holds iff it holds at the points of a grid with D_e + 1 different values of x_e.  I take lo_e, hi_e and
points between them; there the weights are small integers and many are 0.  The system: one equation for every grid point and every
product of two coefficients of Q; one column for every (row, j).  Every column is scaled by a positive number (cleared denominators)."""
import itertools
import numpy as np
from math import gcd
from fractions import Fraction
import boxrows as BR
from boxrows import Bad, dec


class Grid:
    def __init__(s, box, D):
        s.D = D; s.del_ = []; s.nodes = []; s.h = []; s.l = []
        for e, (lo, hi) in enumerate(box):
            m = {1: 1, 2: 1, 3: 2, 4: 4, 5: 4}.get(D[e] + 1)
            if m is None: raise Bad('degree above 4')
            pts = [lo, hi, (lo + hi) / 2, lo + (hi - lo) / 4, lo + 3 * (hi - lo) / 4][:D[e] + 1]
            d = 1
            for x in pts: d = d * x.denominator // gcd(d, x.denominator)
            s.del_.append(d); p = [int(x * d) for x in pts]; s.nodes.append(p); s.h.append([int(hi * d) - v for v in p]); s.l.append([v - int(lo * d) for v in p])
        assert all(len(set(p)) == D[e] + 1 for e, p in enumerate(s.nodes))
        s.shape = tuple(len(p) for p in s.nodes); s.size = s.shape[0] * s.shape[1] * s.shape[2]; s.V = {}; s.w = {}

    def vander(s, e, n):
        """[node][i] = p^i d^(n - i): a polynomial of degree <= n in x_e at the nodes, times d^n"""
        if (e, n) not in s.V: s.V[e, n] = np.array([[p ** i * s.del_[e] ** (n - i) for i in range(n + 1)] for p in s.nodes[e]], dtype=object)
        return s.V[e, n]

    def values(s, R, n):
        """values of the row R (degrees <= n) at the grid, times prod d_e^n_e:  array [unknown (55), node]"""
        A = np.zeros((55, n[0] + 1, n[1] + 1, n[2] + 1), dtype=object); tot = 0
        for u, p in R.items():
            for a, c in p.items(): A[(u, *dec(a))] = c; tot = max(tot, abs(c))
        big = tot * (n[0] + 1) * (n[1] + 1) * (n[2] + 1)
        for e in range(3): big *= max(abs(int(v)) for v in s.vander(e, n[e]).ravel())
        if big < 2 ** 62: A = A.astype(np.int64); V = [s.vander(e, n[e]).astype(np.int64) for e in range(3)]
        else: V = [s.vander(e, n[e]) for e in range(3)]
        A = np.tensordot(A, V[0], axes=(1, 1)); A = np.tensordot(A, V[1], axes=(1, 1)); A = np.tensordot(A, V[2], axes=(1, 1)); return A.reshape(55, -1)

    def weight(s, a, b):
        """h^a l^b at the grid"""
        if (a, b) not in s.w:
            f = [np.array([h ** a[e] * l ** b[e] for h, l in zip(s.h[e], s.l[e])], dtype=np.int64) for e in range(3)]
            s.w[a, b] = (f[0][:, None, None] * f[1][None, :, None] * f[2][None, None, :]).ravel()
        return s.w[a, b]


def leaf_columns(R, box, D, cols, mirror=False):
    """list of columns, each an array [55, nodes] of integers; R: boxrows.ChartRows"""
    G = Grid(box, D); BF = BR.BoxFrame(box); out = []; vals = {}
    for r, j in cols:
        rr = BR.flip(r) if mirror else r
        if rr[0] == 'Q2':
            if any(j): raise Bad('Q2 with a monomial')
            W = BF.q2(R, rr)
            if not W: raise Bad('Q2 row is 0')
            E = [dec(a) for p in W.values() for a in p]
            if any(x < 0 or x > d for e in E for x, d in zip(e, D)): raise Bad('Q2 row outside of the degree of the leaf')
            out.append(G.values(W, D)); continue
        row, n, strict = R.row(rr)
        if rr not in vals:
            if any(x > d for x, d in zip(n, D)): raise Bad('a row of higher degree than the leaf')
            vals[rr] = G.values(row, n)
        a = tuple(d - x - y for d, x, y in zip(D, n, j))
        if min(a) < 0 or min(j) < 0: raise Bad('a weight with a negative exponent')
        w = G.weight(a, tuple(j)); v = vals[rr]; out.append(v * w if v.dtype != object else v * w.astype(object))
    return out, G
