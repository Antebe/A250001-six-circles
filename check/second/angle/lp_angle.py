"""For each undrawn arrangement: is the system of my angle inequalities (triples, quadruples, 0 < theta < 1) infeasible?
Float LP (HiGHS) to find the answer, then an exact rational Farkas certificate: multipliers y >= 0, not all zero, with sum y_k * (row_k) = 0
in the coefficients and sum y_k * const_k <= 0, which contradicts 'all rows > 0'."""
import sys, pickle
from fractions import Fraction as Fr
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog

def parse(fn):
    arrs = []; cur = None
    for l in open(fn):
        f = l.split()
        if f[0] == 'A': cur = {'idx': int(f[1]), 'pairs': [], 'rows': []}; arrs.append(cur)
        elif f[0] == 'P': cur['pairs'] = [(int(f[i]), int(f[i + 1])) for i in range(1, len(f), 2)]
        else: cur['rows'].append((f[0], int(f[1]), [(int(f[t]), int(f[t + 1]), int(f[t + 2])) for t in range(2, len(f), 3)]))
    return arrs

def solve(a, kinds='KNQ'):
    pairs = a['pairs']; pi = {p: k for k, p in enumerate(pairs)}; nv = len(pairs)
    rows = []       # (const, coef vector): const + coef.theta > 0
    for kind, cst, terms in a['rows']:
        if kind not in kinds: continue
        c = [0] * nv
        for i, j, co in terms: c[pi[(i, j)]] += co
        rows.append((cst, c))
    for k in range(nv):
        c = [0] * nv; c[k] = 1; rows.append((0, c))          # theta > 0
        c = [0] * nv; c[k] = -1; rows.append((1, c))         # 1 - theta > 0
    # maximise eps subject to const + coef.theta >= eps, eps <= 1
    A = np.array([[-x for x in c] + [1.0] for _, c in rows]); b = np.array([float(cst) for cst, _ in rows])
    res = linprog(c=[0.0] * nv + [-1.0], A_ub=A, b_ub=b, bounds=[(None, None)] * nv + [(None, 1.0)], method='highs')
    if res.status != 0: return a['idx'], 'lp status %d' % res.status, None
    eps = -res.fun
    if eps > 1e-7: return a['idx'], 'feasible', eps
    # exact certificate from the dual values
    y = -np.array(res.ineqlin.marginals)
    for scale in (None, 1, 2, 3, 4, 6, 12, 24, 60, 120, 720, 5040):
        if scale is None:
            pos = y[y > 1e-9]
            if len(pos) == 0: break
            yy = [Fr(float(v / pos.min())).limit_denominator(5040) if v > 1e-9 else Fr(0) for v in y]
        else:
            yy = [Fr(round(float(v) * scale * len(rows))) for v in y]
        if not any(yy): continue
        if all(sum(yy[k] * rows[k][1][v] for k in range(len(rows))) == 0 for v in range(nv)) and sum(yy[k] * rows[k][0] for k in range(len(rows))) <= 0:
            return a['idx'], 'infeasible', sum(1 for v in yy if v)
    return a['idx'], 'float infeasible, no exact certificate', eps

if __name__ == '__main__':
    arrs = parse(sys.argv[1])
    with Pool(10) as p: res = p.map(solve, arrs, chunksize=50)
    from collections import Counter
    print(Counter(r[1] for r in res))
    pickle.dump(res, open(sys.argv[2], 'wb'))
