"""geo.py -- a drawing (circles in the plane, exact dyadic rationals) -> its map, the isomorphisms to a code map,
and the true vectors c_k, p_v of R^{3,1} labelled as in the code.  Rigorous where it matters (python-flint arb balls;
an order is accepted only if the balls are disjoint).

Plane point (x, y)  ->  future null vector p = (2x, 2y, x^2+y^2-1, x^2+y^2+1)   (inverse stereographic projection).
Circle centre (a, b), radius r, interior disc  ->  c = (-a, -b, (1-K)/2, -(1+K)/2), K = a^2+b^2-r^2:
   <p, c> = (x-a)^2 + (y-b)^2 - r^2   (negative inside),   <c, c> = r^2.   (Unit vector: c / r; signs do not change.)
"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
from fractions import Fraction
from flint import arb, ctx
import math

ctx.prec = 256


class Undecided(Exception):
    pass


def sgn(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    raise Undecided


def A(q):
    return arb(q.numerator) / arb(q.denominator) if isinstance(q, Fraction) else arb(q)


class Drawing:
    def __init__(self, circ):
        """circ: list of (x, y, r) Fractions, r > 0"""
        self.circ = circ
        n = len(circ)
        self.n = n
        self.cross = {}
        pts = []                      # (i, j, s, X, Y)  s = +1: left of the direction centre_i -> centre_j
        for i in range(n):
            xi, yi, ri = circ[i]
            for j in range(i + 1, n):
                xj, yj, rj = circ[j]
                dx, dy = xj - xi, yj - yi
                d2 = dx * dx + dy * dy
                if d2 == 0:
                    if ri == rj:
                        raise Undecided('equal circles')
                    continue
                Aij = d2 + ri * ri - rj * rj
                G = 4 * d2 * ri * ri - Aij * Aij
                if G == 0:
                    raise Undecided('tangent')
                if G < 0:
                    continue
                s = A(G).sqrt()
                for sg in (1, -1):
                    X = A(xi) + (A(Aij * dx) - sg * s * A(dy)) / A(2 * d2)
                    Y = A(yi) + (A(Aij * dy) + sg * s * A(dx)) / A(2 * d2)
                    pts.append((i, j, sg, X, Y))
                self.cross[(i, j)] = (len(pts) - 2, len(pts) - 1)
        self.pts = pts
        V = len(pts)
        self.V = V
        # no point of two circles on a third
        for v, (i, j, sg, X, Y) in enumerate(pts):
            for k in range(n):
                if k in (i, j):
                    continue
                xk, yk, rk = circ[k]
                sgn((X - A(xk)) ** 2 + (Y - A(yk)) ** 2 - A(rk * rk))
        # tangent directions (counterclockwise along circle k) at each point
        def tang(v, k):
            X, Y = pts[v][3], pts[v][4]
            xk, yk, _ = circ[k]
            return (-(Y - A(yk)), X - A(xk))
        self.tang = tang
        # darts: slot 0 = forward along i; ccw order
        self.slot = {}
        for v, (i, j, sg, X, Y) in enumerate(pts):
            ti, tj = tang(v, i), tang(v, j)
            cr = sgn(ti[0] * tj[1] - ti[1] * tj[0])
            if cr > 0:
                order = [(i, 1), (j, 1), (i, -1), (j, -1)]
            else:
                order = [(i, 1), (j, -1), (i, -1), (j, 1)]
            for t, key in enumerate(order):
                self.slot[(v, key)] = 4 * v + t
        # order of the points on each circle, counterclockwise
        tw = [-1] * (4 * V)
        for k in range(n):
            on = [v for v in range(V) if k in pts[v][:2]]
            if not on:
                continue
            xk, yk, _ = circ[k]
            vec = {v: (pts[v][3] - A(xk), pts[v][4] - A(yk)) for v in on}
            fl = sorted((math.atan2(float(vec[v][1].mid()), float(vec[v][0].mid())), v) for v in on)
            # reference direction in the middle of the largest gap of the float angles
            gaps = [((fl[(t + 1) % len(fl)][0] - fl[t][0]) % (2 * math.pi), t) for t in range(len(fl))]
            if len(fl) == 1:
                raise Undecided('one point')
            g, t = max(gaps)
            ref = fl[t][0] + g / 2
            rx, ry = Fraction(math.cos(ref)), Fraction(math.sin(ref))
            # angle measured from -ref: the cut is at +ref, inside the empty gap
            ang = {}
            for v in on:
                ux, uy = vec[v]
                cr = A(rx) * uy - A(ry) * ux
                dt = A(rx) * ux + A(ry) * uy
                a = arb.atan2(-cr, -dt)
                ang[v] = a
            seq = sorted(on, key=lambda v: float(ang[v].mid()))
            for t in range(len(seq) - 1):
                if not (ang[seq[t]] < ang[seq[t + 1]]):
                    raise Undecided('order on circle')
            for t in range(len(seq)):
                v, w = seq[t], seq[(t + 1) % len(seq)]
                x, y = self.slot[(v, (k, 1))], self.slot[(w, (k, -1))]
                if tw[x] >= 0 or tw[y] >= 0:
                    raise Undecided('dart used twice')
                tw[x], tw[y] = y, x
        if any(x < 0 for x in tw):
            raise Undecided('incomplete map')
        self.tw = tw
        self.dart_circle = [None] * (4 * V)
        for (v, (k, _)), d in self.slot.items():
            self.dart_circle[d] = k
        self.dart_dir = {d: key for (v, key), d in self.slot.items()}

    def dart_vector(self, d):
        v = d >> 2
        k, s = self.dart_dir[d]
        t = self.tang(v, k)
        r = A(self.circ[k][2])
        return (s * t[0] / r, s * t[1] / r)        # unit vector

    def inside_planar(self, k, X, Y):
        xk, yk, rk = self.circ[k]
        return sgn((X - A(xk)) ** 2 + (Y - A(yk)) ** 2 - A(rk * rk)) < 0

    def sector_side(self, d1, d2, k):
        """is the sector between the adjacent darts d1, d2 (same vertex) inside the planar disc of circle k?"""
        v = d1 >> 2
        i, j, _, X, Y = self.pts[v]
        if k not in (i, j):
            return self.inside_planar(k, X, Y)
        u1, u2 = self.dart_vector(d1), self.dart_vector(d2)
        wx, wy = u1[0] + u2[0], u1[1] + u2[1]
        xk, yk, _ = self.circ[k]
        return sgn(wx * (A(xk) - X) + wy * (A(yk) - Y)) > 0

    def null(self, v):
        X, Y = self.pts[v][3], self.pts[v][4]
        q = X * X + Y * Y
        return [2 * X, 2 * Y, q - 1, q + 1]

    def cvec(self, k):
        a, b, r = self.circ[k]
        K = a * a + b * b - r * r
        return [-a, -b, (1 - K) / 2, -(1 + K) / 2]


def isomorphisms(V, tw, D):
    """all isomorphisms of the code map (V, tw) onto the map of the drawing D.
    returns list of (phi, o): phi[d] = dart of D, o = +1 orientation preserving, -1 reversing."""
    if D.V != V:
        return []
    res = []
    for v0 in range(V):
        for j0 in range(4):
            for o in (1, -1):
                base = {0: (v0, j0)}
                phi = [-1] * (4 * V)
                used = {v0}
                ok = True
                st = [0]
                while st and ok:
                    v = st.pop()
                    w, jw = base[v]
                    for j in range(4):
                        d = 4 * v + j
                        e = 4 * w + ((jw + o * j) % 4)
                        phi[d] = e
                    for j in range(4):
                        d = 4 * v + j
                        t = tw[d]
                        te = D.tw[phi[d]]
                        u, k = t >> 2, t & 3
                        uu, kk = te >> 2, te & 3
                        ju = (kk - o * k) % 4
                        if u in base:
                            if base[u] != (uu, ju):
                                ok = False
                                break
                        else:
                            if uu in used:
                                ok = False
                                break
                            base[u] = (uu, ju)
                            used.add(uu)
                            st.append(u)
                if ok and len(base) == V:
                    # full check
                    if all(D.tw[phi[d]] == phi[tw[d]] for d in range(4 * V)):
                        res.append((phi, o))
    return res
