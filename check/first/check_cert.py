"""Independent exact checker for angle certificates (one line for each arrangement in proofs/angle/angle_6.jsonl.gz; the certificates were made with angle_cert3.py).

For each arrangement: rebuild the angle model from angdump data, take the certificate's facts, and
check in exact rational arithmetic that
  (1) every winding integer's box contains all values compatible with its row (winding_range_ok),
  (2) every leaf's multipliers prove eps <= 0 (or LP infeasibility) on the leaf's box, using
      c.x = lam.Ax + (c - A^T lam).x >= sum_r min(lam_r lo_r, lam_r hi_r) + sum_j min over the box,
  (3) the leaf boxes cover the whole integer box (reconstructed binary partition).
No floating point and no LP solver is used.
usage: angdump3 6 < ids | python3 check_cert.py   -> 'id OK nleaves' / 'id FAIL reason'
env PACKED=proofs/angle/angle_6.jsonl.gz: the certificates are the lines of this file; without it one file certs/<id>.json per arrangement in the current folder
"""
import sys, os, json, gzip
from fractions import Fraction as Fr
sys.argv = sys.argv[:1]
import angle_cert3 as ac

def lower_bound(rows, cols, lbs, ubs, lam, cvec):
    mu = {x: Fr(cvec.get(x, 0)) for x in cols}
    for l, (c, _, _) in zip(lam, rows):
        if l:
            for x, a in c.items(): mu[x] -= l * a
    LB = Fr(0)
    for l, (c, lo, hi) in zip(lam, rows):
        if l > 0:
            if lo is None: return None
            LB += l * lo
        elif l < 0:
            if hi is None: return None
            LB += l * hi
    for x in cols:
        m = mu[x]
        if m > 0: LB += m * lbs[x]
        elif m < 0: LB += m * ubs[x]
    return LB

def covers(box_lo, box_hi, leaves, intvars):
    """leaves: list of (lo dict, hi dict) restricted to this box; True if their union covers all integer points"""
    for lo, hi in leaves:
        if all(lo.get(x, box_lo[x]) <= box_lo[x] and hi.get(x, box_hi[x]) >= box_hi[x] for x in intvars):
            return True
    if not leaves: return False
    for x in intvars:
        for lo, hi in leaves:
            if x in hi and box_lo[x] <= hi[x] < box_hi[x]:
                t = hi[x]
                left = [(l, h) for l, h in leaves if h.get(x, box_hi[x]) <= t]
                right = [(l, h) for l, h in leaves if l.get(x, box_lo[x]) >= t + 1]
                if len(left) + len(right) == len(leaves):
                    bh = dict(box_hi); bh[x] = t; bl = dict(box_lo); bl[x] = t + 1
                    return covers(box_lo, bh, left, intvars) and covers(bl, box_hi, right, intvars)
    return False

def check(A, cert, M=None):
    if M is None: M = ac.build(A)
    by_desc = {}
    for fi, (d, _) in enumerate(M.facts): by_desc.setdefault(d, []).append(fi)
    used = []; seen = {}
    for d in cert['facts']:
        lst = by_desc.get(d)
        if not lst: return 'unknown fact ' + d
        k = seen.get(d, 0)
        if k >= len(lst): return 'fact multiplicity ' + d
        used.append(lst[k]); seen[d] = k + 1
    if not ac.winding_range_ok(M, used): return 'winding range'
    rows = [M.rows[r] for f in used for r in M.facts[f][1]]
    cols = sorted({x for (c, _, _) in rows for x in c} | {M.EPS})
    intvars = [x for x in cols if M.isint[x]]
    leaves = []
    for lf in cert['leaves']:
        lo = {int(k.split('#')[1]): Fr(v) for k, v in lf['lo'].items()}
        hi = {int(k.split('#')[1]): Fr(v) for k, v in lf['hi'].items()}
        lam = [Fr(v) for v in lf['lam']]
        if len(lam) != len(rows): return 'multiplier length'
        if not set(lo) | set(hi) <= set(intvars): return 'leaf box of a variable that is not an integer'
        if any(v < M.lb[x] for x, v in lo.items()) or any(v > M.ub[x] for x, v in hi.items()): return 'leaf box outside of the range'
        lbs = list(M.lb); ubs = list(M.ub)
        for x, v in lo.items(): lbs[x] = v
        for x, v in hi.items(): ubs[x] = v
        if lf['kind'] == 'eps':
            LB = lower_bound(rows, cols, lbs, ubs, lam, {M.EPS: -1})
            if LB is None or LB < 0: return 'leaf bound fails'
        else:
            LB = lower_bound(rows, cols, lbs, ubs, lam, {})
            if LB is None or LB <= 0: return 'leaf ray fails'
        leaves.append((lo, hi))
    if not covers({x: M.lb[x] for x in intvars}, {x: M.ub[x] for x in intvars}, leaves, intvars):
        return 'leaves do not cover the integer box'
    return None

if __name__ == '__main__':
  packed = {}
  if os.environ.get('PACKED'):
    for l in gzip.open(os.environ['PACKED'], 'rt'): c = json.loads(l); assert c['id'] not in packed; packed[c['id']] = c
  for A in ac.blocks():
    try: cert = packed[A['id']] if packed else json.load(open(f'certs/{A["id"]}.json' if A['N'] == 6 else f'certs{A["N"]}/{A["id"]}.json'))
    except (FileNotFoundError, KeyError): print(A['id'], 'FAIL no-certificate', flush=True); continue
    if cert['id'] != A['id']: print(A['id'], 'FAIL certificate of another arrangement', flush=True); continue
    r = check(A, cert)
    print(A['id'], 'OK' if r is None else 'FAIL ' + r, len(cert['leaves']), flush=True)
