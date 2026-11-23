"""qlp: plane arrangement + quadric relaxation.
6 planes h_k in R^4 (homogeneous functionals, 3 moduli after PGL(4)), quadric Q (symmetric 4x4, 10 coefficients).
For fixed planes every combinatorial condition used here is LINEAR in Q:
  line l_ij = {h_i = h_j = 0}; marked rays X_ijk on it; the two vertices of circles i, j lie in the arcs of l_ij whose
  sign vectors (wrt the other 4 planes) are the side vectors of the vertices in T (existence of those arcs = chirotope test);
  rays between the two vertex arcs are inside (Q < 0), the other marked rays outside (Q > 0); inside rays lie in one
  nappe (Q(X, X') < 0); both roots in one arc: Q(P, R) < 0 for its end rays; non-crossing pair: Q > 0 on sampled rays.
Relaxation only (signature of Q not imposed): infeasible for all planes => not circularizable.
"""
import sys, itertools, math
import numpy as np
from scipy.optimize import linprog

IDX = [(a, b) for a in range(4) for b in range(a, 4)]


def qrow(x, y):
    return np.array([(x[a] * y[b] + x[b] * y[a]) / (1 if a != b else 2) for a, b in IDX])   # Q(x,y) = row . q


def tdata(A):
    """A from hyp_lp.blocks -> {'N', 'pairs': {(i,j): [side dict of v, side dict of v']}, 'non': [(i,j)]}"""
    N = A['N']; byp = {}
    for v, (i, j) in A['X'].items():
        byp.setdefault((min(i, j), max(i, j)), []).append({k: (1 if A['S'][(v, k)] > 0 else -1) for k in range(N) if k not in (i, j)})
    non = [p for p in itertools.combinations(range(N), 2) if p not in byp]
    return {'N': N, 'pairs': byp, 'non': non}


def geom(H):
    """per pair: basis, sorted rays (angle, k, vector in R^4), arc sign vectors"""
    N = len(H); G = {}
    for i, j in itertools.combinations(range(N), 2):
        _, _, Vt = np.linalg.svd(H[[i, j]]); B = Vt[2:].T                      # 4x2 basis of the line
        oth = [k for k in range(N) if k not in (i, j)]
        rays = []
        for k in oth:
            a = H[k] @ B; u = np.array([-a[1], a[0]]); u /= np.linalg.norm(u)
            th = math.atan2(u[1], u[0])
            if th < 0: th += math.pi; u = -u
            if th >= math.pi: th -= math.pi; u = -u
            rays.append((th, k, B @ u)); rays.append((th + math.pi, k, -(B @ u)))
        rays.sort(key=lambda r: r[0])
        arcs = []
        nr = len(rays)
        for a in range(nr):
            t0 = rays[a][0]; t1 = rays[(a + 1) % nr][0] + (2 * math.pi if a == nr - 1 else 0)
            y = B @ np.array([math.cos((t0 + t1) / 2), math.sin((t0 + t1) / 2)])
            arcs.append(tuple(1 if H[k] @ y > 0 else -1 for k in oth))
        G[(i, j)] = (B, oth, rays, arcs)
    return G


def build(T, G, tau):
    """rows (coef, kind) with kind -1: Q.. <= -t, +1: >= t; returns None if (planes, tau) is inconsistent with T"""
    rows = []; inside = {}
    for (i, j), vs in T['pairs'].items():
        B, oth, rays, arcs = G[(i, j)]
        tgt = [tuple(tau[k] * s[k] for k in oth) for s in vs]
        if tgt[0] not in arcs or tgt[1] not in arcs: return None
        a0 = arcs.index(tgt[0]); a1 = arcs.index(tgt[1])
        K = [k for k in oth if vs[0][k] != vs[1][k]]
        ins = None
        if a0 != a1:
            f = [(a0 + 1 + t) % 8 for t in range((a1 - a0) % 8)]; b = [(a1 + 1 + t) % 8 for t in range((a0 - a1) % 8)]
            if len(K) < 4: ins = f if len(f) == len(K) else b
            if ins is not None and sorted(rays[r][1] for r in ins) != sorted(K): return None
        elif K: return None
        if a0 != a1 and ins is None:                       # all four planes separate: orientation undetermined here
            for k in oth: rows.append((qrow(rays[0][2], rays[0][2]) * 0 + qrow(*(2 * [next(r[2] for r in rays if r[1] == k)])), -1))
            continue
        insk = set()
        for r in (ins or []):
            _, k, x = rays[r]; insk.add(k); tri = tuple(sorted((i, j, k)))
            if tri in inside and np.dot(inside[tri], x) < 0: return None      # same triple point, opposite nappes
            inside[tri] = x; rows.append((qrow(x, x), -1))
        for k in oth:
            if k not in insk:
                x = next(r[2] for r in rays if r[1] == k); rows.append((qrow(x, x), 1))
        if a0 == a1:
            P = rays[a0][2]; R = rays[(a0 + 1) % 8][2]; rows.append((qrow(P, R), -1))
    for (i, j) in T['non']:
        B, oth, rays, arcs = G[(i, j)]
        for r in rays[:4]: rows.append((qrow(r[2], r[2]), 1))
        for t in range(12):
            y = B @ np.array([math.cos(math.pi * t / 12), math.sin(math.pi * t / 12)]); rows.append((qrow(y, y), 1))
    xs = list(inside.values())
    for a in range(len(xs)):
        for b in range(a + 1, len(xs)): rows.append((qrow(xs[a], xs[b]), -1))
    return rows


def solve(rows):
    A = np.array([np.append(-k * c, 1.0) for c, k in rows])     # k*(c.q) >= t
    res = linprog(np.append(np.zeros(10), -1.0), A_ub=A, b_ub=np.zeros(len(rows)), bounds=[(-1, 1)] * 10 + [(None, 1)], method='highs')
    if res.status != 0: return -1.0, None
    return res.x[10], res.x[:10]


def qmat(q):
    Q = np.zeros((4, 4))
    for (a, b), v in zip(IDX, q): Q[a, b] = Q[b, a] = v
    return Q


def best(T, H, taus=None):
    """max over tau of the LP margin; returns (t, tau, q, nconsistent)"""
    H = H / np.linalg.norm(H, axis=1)[:, None]
    G = geom(H); N = T['N']; out = (-2.0, None, None); nc = 0
    for tau in (taus or [(1,) + t for t in itertools.product((1, -1), repeat=N - 1)]):
        rows = build(T, G, tau)
        if rows is None: continue
        nc += 1; t, q = solve(rows)
        if t > out[0]: out = (t, tau, q)
    return out + (nc,)


def random_T(rng, N=6):
    """random circles on the sphere -> (T, H) with the true planes; None if some vertex/tangency is too degenerate"""
    n = rng.normal(size=(N, 3)); n /= np.linalg.norm(n, axis=1)[:, None]; d = rng.uniform(-0.7, 0.7, size=N)
    H = np.hstack([n, -d[:, None]]); pairs = {}; non = []
    for i, j in itertools.combinations(range(N), 2):
        _, _, Vt = np.linalg.svd(H[[i, j]]); B = Vt[2:].T
        J = np.diag([1, 1, 1, -1.0]); M = B.T @ J @ B
        if np.linalg.det(M) >= 0: non.append((i, j)); continue
        # roots of u^T M u = 0
        a, b, c = M[0, 0], 2 * M[0, 1], M[1, 1]; vs = []
        for sg in (1, -1):
            if abs(a) > 1e-12: u = np.array([(-b + sg * math.sqrt(b * b - 4 * a * c)) / (2 * a), 1.0])
            else: u = np.array([1.0, 0.0]) if sg > 0 else np.array([-c / b, 1.0])
            x = B @ u; x = x / x[3]
            vs.append({k: (1 if H[k] @ x > 0 else -1) for k in range(N) if k not in (i, j)})
            if min(abs(H[k] @ x) for k in range(N) if k not in (i, j)) < 1e-6: return None
        pairs[(i, j)] = vs
    return {'N': N, 'pairs': pairs, 'non': non}, H


if __name__ == '__main__':
    rng = np.random.default_rng(1); ok = 0; tot = 0
    for _ in range(200):
        r = random_T(rng)
        if r is None: continue
        T, H = r; t, tau, q, nc = best(T, H, taus=[(1,) * 6]); tot += 1; ok += t > 1e-9
    print('sanity: true planes feasible', ok, 'of', tot)
