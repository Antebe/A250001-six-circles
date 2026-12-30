"""How many of the undrawable arrangements have a certificate WITHOUT K rows (only missing regions and 0 < theta < 1)?
Same linear programs as independent-check/lp_final.py, with the K rows left out; exact rational certificates from the dual
values, checked exactly.  Output: data/nonly_certificates.json (same format as angle_certificates.json, row numbers in the
order: N rows in the order of ineq, then for every crossing pair theta > 0 and 1 - theta > 0)."""
import sys, json
from fractions import Fraction as Fr
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, 'scripts')
import tables

CODES = None
def rows_of(idx):
    global CODES
    if CODES is None: CODES = [l.strip() for l in open('../six-circle-arrangements/data/arr_6.txt')]
    n, T = tables.table(CODES[idx]); pairs, rows = tables.rows(n, T)
    pi = {p: k for k, p in enumerate(pairs)}; nv = len(pairs); out = []
    for text, kind, (i, j, k), bits in rows:
        if kind != 'N': continue
        f = text.split(); cst = int(f[1]); c = [0] * nv
        for t in range(2, len(f), 3): c[pi[(int(f[t]), int(f[t + 1]))]] += int(f[t + 2])
        out.append((cst, c))
    for k in range(nv):
        c = [0] * nv; c[k] = 1; out.append((0, c)); c = [0] * nv; c[k] = -1; out.append((1, c))
    return nv, out

def verify(nv, rows, y):
    return (len(y) == len(rows) and all(v >= 0 for v in y) and any(v > 0 for v in y)
            and all(sum(y[k] * rows[k][1][v] for k in range(len(rows))) == 0 for v in range(nv))
            and sum(y[k] * rows[k][0] for k in range(len(rows))) <= 0)

def solve(idx):
    nv, rows = rows_of(idx)
    if nv == 0: return idx, 'feasible'
    A = np.array([[-x for x in c] + [1.0] for _, c in rows]); b = np.array([float(cst) for cst, _ in rows])
    res = linprog(c=[0.0] * nv + [-1.0], A_ub=A, b_ub=b, bounds=[(None, None)] * nv + [(None, 1.0)], method='highs')
    if res.status != 0: return idx, None
    if -res.fun > 1e-7: return idx, 'feasible'
    y = -np.array(res.ineqlin.marginals); pos = y[y > 1e-9]
    if len(pos) == 0: return idx, None
    for den in (1, 2, 3, 4, 6, 12, 60, 5040):
        yy = [Fr(float(v / pos.min())).limit_denominator(den) if v > 1e-9 else Fr(0) for v in y]
        if verify(nv, rows, yy): return idx, [(k, str(v)) for k, v in enumerate(yy) if v]
    return idx, None

if __name__ == '__main__':
    undrawn = [int(l) for l in open('../independent-check/results/my_undrawn.txt') if l.strip()]
    with Pool(2) as p: res = p.map(solve, undrawn, chunksize=100)
    cert = {i: c for i, c in res if isinstance(c, list)}
    print('undrawable %d: certificate without K rows %d, feasible without K rows %d, failed %d'
          % (len(undrawn), len(cert), sum(1 for i, c in res if c == 'feasible'), sum(1 for i, c in res if c is None)))
    json.dump({str(i): c for i, c in cert.items()}, open('data/nonly_certificates.json', 'w'))
    full = set(int(k) for k in json.load(open('../independent-check/results/angle_certificates.json')))
    print('of the 7,842 with a certificate: %d also have one without K rows; outside the 7,842: %d'
          % (len(set(cert) & full), len(set(cert) - full)))
