"""sim.py -- my own geometry: drawings as (Q, six planes) in the paraboloid model, the labelled arrangement and the key of a
position, and the motions of Section 14 carried out numerically (all event times are roots of explicit polynomials in t).

Model: a point (x, y) of the plane is the null vector X = (x, y, x^2 + y^2, 1); Q(X) = x^2 + y^2 - w s (signature (3,1));
the circle (x - u)^2 + (y - v)^2 = r^2 is the plane h = (-2u, -2v, 1, u^2 + v^2 - r^2), h < 0 on the disc (for future X, s > 0).
Future null vectors: Q(X, e) < 0 for a future timelike e.
"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import itertools, math
import numpy as np
import kf

PAIRS, TRI, SUB = kf.PAIRS, kf.TRI, kf.SUB
G0 = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, -0.5], [0, 0, -0.5, 0]], dtype=float)
E0 = np.array([0.0, 0.0, 1.0, 1.0])            # Q(E0, E0) = -1, future


def planes_of(circles):
    return np.array([[-2 * u, -2 * v, 1.0, u * u + v * v - r * r] for u, v, r in circles])


def nullspace(M, k):
    _, s, Vt = np.linalg.svd(np.atleast_2d(M))
    return Vt[-k:]


def cof3(a, b, c):
    M = np.array([a, b, c]); out = np.zeros(4)
    for j in range(4):
        m = np.delete(M, j, axis=1); out[j] = (-1) ** (j + 3) * np.linalg.det(m)
    return out


def key_of(H):
    m = [np.linalg.det(H[list(S)]) for S in SUB]
    return kf.norm([1 if x > 0 else -1 for x in m]), min(abs(x) for x in m)


class Pos:
    """a position: G (4x4 symmetric, signature (3,1)), H (6x4), e (future timelike)"""
    def __init__(s, G, H, e):
        s.G = np.array(G, dtype=float); s.H = np.array(H, dtype=float); s.e = np.array(e, dtype=float)
        assert s.e @ s.G @ s.e < 0

    def Q(s, x, y): return x @ s.G @ y

    def future_null_on_line(s, i, j):
        """the two future null vectors on L_ij, or None if the line misses the sphere"""
        u, w = nullspace(s.H[[i, j]], 2)
        A, B, C = s.Q(u, u), s.Q(u, w), s.Q(w, w)
        disc = B * B - A * C
        if disc <= 0: return None, disc
        pts = []
        # A x^2 + 2 B x y + C y^2 = 0
        if abs(A) > abs(C):
            for sg in (1, -1):
                y = 1.0; x = (-B + sg * math.sqrt(disc)) / A; pts.append(x * u + y * w)
        else:
            for sg in (1, -1):
                x = 1.0; y = (-B + sg * math.sqrt(disc)) / C; pts.append(x * u + y * w)
        out = []
        for p in pts:
            p = p / np.linalg.norm(p)
            if s.Q(p, s.e) > 0: p = -p
            out.append(p)
        return out, disc

    def arrangement(s):
        """(LA, info) in the labels 0..5 of the position; info = minimal separations (for the reliability of the result)"""
        n = 6; sep = []; pts = {}
        for i, j in PAIRS:
            P, disc = s.future_null_on_line(i, j)
            sep.append(abs(disc))
            if P is not None: pts[i, j] = P
        Gi = np.linalg.inv(s.G); seq = {}; ins = {}
        for c in range(n):
            B = nullspace(s.H[c], 3)                           # rows: basis of plane c
            Gc = B @ s.G @ B.T
            lam, U = np.linalg.eigh(Gc)
            order = np.argsort(-lam); lam = lam[order]; U = U[:, order]
            if not (lam[0] > 0 and lam[1] > 0 and lam[2] < 0): return None, ('plane', c)
            f = [(U[:, t] @ B) / math.sqrt(abs(lam[t])) for t in range(3)]
            if s.Q(f[2], s.e) > 0: f[2] = -f[2]
            x0 = f[0] + f[2]; tau = f[1]; nu = -(Gi @ s.H[c])
            o = np.linalg.det(np.array([x0, tau, nu, s.e]))
            pos_dir = 1 if o < 0 else -1                       # det < 0: increasing angle has the disc on the left
            items = []
            for d in range(n):
                if d == c: continue
                key = (min(c, d), max(c, d))
                if key not in pts: continue
                for x in pts[key]:
                    al, be, ga = s.Q(x, f[0]), s.Q(x, f[1]), -s.Q(x, f[2])
                    th = math.atan2(be, al)
                    t_pos = pos_dir * (-math.sin(th) * f[0] + math.cos(th) * f[1])
                    e = 1 if s.H[d] @ t_pos < 0 else 0
                    items.append((pos_dir * th, d, e, abs(s.H[d] @ t_pos)))
            items.sort()
            if len(items) > 1:
                ang = [t for t, _, _, _ in items]
                gaps = [(ang[(k + 1) % len(ang)] - ang[k]) % (2 * math.pi) for k in range(len(ang))]
                sep.append(min(gaps)); sep.append(min(it[3] for it in items))
            seq[c] = [(d, e) for _, d, e, _ in items]
            for d in range(n):
                if d != c and (min(c, d), max(c, d)) not in pts:
                    v = s.H[d] @ x0; ins[(c, d)] = 1 if v < 0 else 0; sep.append(abs(v) / np.linalg.norm(s.H[d]))
        A = kf.LA(seq, ins)
        # consistency: at every crossing one enters and the other leaves
        for c in range(n):
            for d, e in seq[c]:
                if seq[d].count((c, 1 - e)) != 1: return None, ('crossing', c, d)
        return A, min(sep) if sep else 1.0

    def key(s): return key_of(s.H)


def from_drawing(circles):
    """a drawing (u, v, r) x 6 -> Pos"""
    return Pos(G0, planes_of(circles), E0)


# ------------------------------------------------------------------ motions

def poly_fit(f, deg, scale=1.0):
    """coefficients (lowest first) of the polynomial f of degree <= deg, from its values at deg+1 points"""
    ts = np.array([scale * k for k in range(deg + 1)], dtype=float)
    vals = np.array([f(t) for t in ts])
    V = np.vander(ts, deg + 1, increasing=True)
    return np.linalg.solve(V, vals)


def pos_roots(c, tmax=None):
    """real roots t > 0 of the polynomial with coefficients c (lowest first)"""
    c = np.array(c, dtype=float)
    while len(c) > 1 and abs(c[-1]) < 1e-14 * max(1e-300, np.max(np.abs(c))): c = c[:-1]
    if len(c) <= 1: return []
    r = np.roots(c[::-1]); out = []
    for z in r:
        if abs(z.imag) < 1e-9 * max(1.0, abs(z.real)) and z.real > 1e-12: out.append(z.real)
    return sorted(out)


class Motion:
    """the pencil p = (a, b, D) applied to the position P0"""
    def __init__(s, P0, p, keepX=()):
        s.P0 = P0; s.p = p; a, b, D = p
        s.sg = 1 if D in (0, 2) else -1
        if D < 2:
            s.F = 0.5 * (np.outer(P0.H[a], P0.H[b]) + np.outer(P0.H[b], P0.H[a]))
            # a future timelike vector for all t: two future null points of circle a (they do not move)
            B = nullspace(P0.H[a], 3); Gc = B @ P0.G @ B.T; lam, U = np.linalg.eigh(Gc); order = np.argsort(-lam); lam = lam[order]; U = U[:, order]
            f = [(U[:, t] @ B) / math.sqrt(abs(lam[t])) for t in range(3)]
            if P0.Q(f[2], P0.e) > 0: f[2] = -f[2]
            s.ea = (f[0] + f[2]) + (-f[0] + f[2])
        s.keepX = keepX

    def at(s, t):
        a, b, D = s.p; P0 = s.P0
        if D < 2: return Pos(P0.G + s.sg * t * s.F, P0.H, s.ea)
        H = P0.H.copy(); H[b] = H[b] + s.sg * t * H[a]
        return Pos(P0.G, H, P0.e)

    def functions(s):
        """[(name, coefficients lowest first)] of all things that can happen (exact up to rounding)"""
        a, b, D = s.p; P0 = s.P0; out = []; sg = s.sg
        if D < 2:
            G, F = P0.G, sg * s.F
            for R in TRI:
                X = cof3(*P0.H[list(R)]); out.append((('tri', R), [X @ G @ X, X @ F @ X]))
            for i, j in PAIRS:
                u, w = nullspace(P0.H[[i, j]], 2)
                A0, A1, B0, B1, C0, C1 = u @ G @ u, u @ F @ u, u @ G @ w, u @ F @ w, w @ G @ w, w @ F @ w
                out.append((('pair', (i, j)), [B0 * B0 - A0 * C0, 2 * B0 * B1 - A0 * C1 - A1 * C0, B1 * B1 - A1 * C1]))
            sc = max(1.0, np.max(np.abs(G)) / max(1e-300, np.max(np.abs(F))))
            out.append((('det',), list(poly_fit(lambda t: np.linalg.det(G + t * F), 4, sc))))
            for c in range(6):
                Bc = nullspace(P0.H[c], 3)
                out.append((('plane', c), list(poly_fit(lambda t, Bc=Bc: np.linalg.det(Bc @ (G + t * F) @ Bc.T), 3, sc))))
        else:
            G = P0.G; Gi = np.linalg.inv(G); h0 = P0.H[b]; h1 = sg * P0.H[a]
            q = lambda x, y: x @ Gi @ y
            for R in TRI:
                if b not in R or a in R: continue
                o = [c for c in R if c != b]
                X0 = cof3(h0, P0.H[o[0]], P0.H[o[1]]); X1 = cof3(h1, P0.H[o[0]], P0.H[o[1]])
                out.append((('tri', R), [X0 @ G @ X0, 2 * X0 @ G @ X1, X1 @ G @ X1]))
            for d in range(6):
                if d in (a, b): continue
                hd = P0.H[d]; dd = q(hd, hd)
                p0, p1, p2 = q(h0, h0), 2 * q(h0, h1), q(h1, h1); r0, r1 = q(h0, hd), q(h1, hd)
                out.append((('pair', tuple(sorted((b, d)))), [p0 * dd - r0 * r0, p1 * dd - 2 * r0 * r1, p2 * dd - r1 * r1]))
            for R in itertools.combinations([c for c in range(6) if c not in (a, b)], 3):
                S = tuple(sorted((b,) + R)); M = [P0.H[c] for c in R]
                out.append((('minor', S), [np.linalg.det(np.array([h0] + M)), np.linalg.det(np.array([h1] + M))]))
            out.append((('plane', b), [q(h0, h0), 2 * q(h0, h1), q(h1, h1)]))
        return out

    def first(s):
        """sorted [(t, name)] of all positive roots"""
        roots = []
        for name, c in s.functions():
            if name[0] == 'tri' and name[1] in s.keepX: continue
            c = np.array(c, dtype=float); m = np.max(np.abs(c))
            if m == 0: continue
            if np.max(np.abs(c[1:])) < 1e-12 * m: continue          # does not change
            for r in pos_roots(c): roots.append((r, name))
        roots.sort()
        return roots
