"""Final run of the triple-angle certificates: every certificate is stored and re-checked in exact arithmetic by a separate function
(multipliers >= 0, not all zero, coefficient sums zero, constant <= 0)."""
import sys, pickle, json
from fractions import Fraction as Fr
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
import lp_angle

def rows_of(a):
    pairs = a['pairs']; pi = {p: k for k, p in enumerate(pairs)}; nv = len(pairs); rows = []
    for kind, cst, terms in a['rows']:
        if kind not in 'KN': continue
        c = [0] * nv
        for i, j, co in terms: c[pi[(i, j)]] += co
        rows.append((cst, c))
    for k in range(nv):
        c = [0] * nv; c[k] = 1; rows.append((0, c)); c = [0] * nv; c[k] = -1; rows.append((1, c))
    return nv, rows

def verify(nv, rows, y):
    return (len(y) == len(rows) and all(v >= 0 for v in y) and any(v > 0 for v in y)
            and all(sum(y[k] * rows[k][1][v] for k in range(len(rows))) == 0 for v in range(nv)) and sum(y[k] * rows[k][0] for k in range(len(rows))) <= 0)

def solve(a):
    nv, rows = rows_of(a)
    A = np.array([[-x for x in c] + [1.0] for _, c in rows]); b = np.array([float(cst) for cst, _ in rows])
    res = linprog(c=[0.0] * nv + [-1.0], A_ub=A, b_ub=b, bounds=[(None, None)] * nv + [(None, 1.0)], method='highs')
    if res.status != 0: return a['idx'], None
    if -res.fun > 1e-7: return a['idx'], 'feasible'
    y = -np.array(res.ineqlin.marginals); pos = y[y > 1e-9]
    if len(pos) == 0: return a['idx'], None
    for den in (1, 2, 3, 4, 6, 12, 60, 5040):
        yy = [Fr(float(v / pos.min())).limit_denominator(den) if v > 1e-9 else Fr(0) for v in y]
        if verify(nv, rows, yy): return a['idx'], [(k, str(v)) for k, v in enumerate(yy) if v]
    return a['idx'], None

if __name__ == '__main__':
    arrs = lp_angle.parse('ineq_undrawn.txt')
    with Pool(10) as p: res = p.map(solve, arrs, chunksize=50)
    cert = {i: c for i, c in res if isinstance(c, list)}
    print('certificates:', len(cert), ' feasible:', sum(1 for i, c in res if c == 'feasible'), ' failed:', sum(1 for i, c in res if c is None))
    # second, separate exact check of every stored certificate
    byidx = {a['idx']: a for a in arrs}; ok = 0
    for i, c in cert.items():
        nv, rows = rows_of(byidx[i]); y = [Fr(0)] * len(rows)
        for k, v in c: y[k] = Fr(v)
        ok += verify(nv, rows, y)
    print('re-checked exactly:', ok)
    json.dump({str(i): c for i, c in cert.items()}, open('angle_certificates.json', 'w'))
    old = pickle.load(open('my_angle_inf.pkl', 'rb')); print('same set as before:', set(cert) == old)
