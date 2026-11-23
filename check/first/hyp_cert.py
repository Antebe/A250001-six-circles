"""hyp_cert: exact Farkas certificates for the hyperbolic cone LP (hyp_lp.py, joint system, DISKS=0).

System of an arrangement: rows  sum_k coef_k x_k >= rhs  (rhs in {0, 1}) from hyp_lp.slice_rows for all slices,
plus the bound rows  d >= 0  of the distance variables.  A certificate is a list of rows with positive integer
multipliers y such that  sum y * row = 0  identically and  sum y * rhs > 0   (=> the system is infeasible
=> the arrangement is not circularizable).
usage: python3.13 hyp_cert.py make  < ids   > certfile      (float LP -> support -> exact rational null vector)
       python3.13 hyp_cert.py check < certfile              (independent of the LP solver: integer arithmetic only)
certificate format:  H id nrows | y rhs coef:var coef:var ...   (var = tuple printed without spaces) | E
"""
import sys, itertools
from fractions import Fraction as Fr
from math import lcm
import numpy as np
from scipy.optimize import linprog
import hyp_lp

hyp_lp.DISKS = False


def system(A):
    """deterministic list of rows (frozenset of (var, coef), rhs)"""
    L = hyp_lp.LP()
    for c in range(A['N']): hyp_lp.slice_rows(A, c, L)
    names = list(L.var)
    rows = [(tuple(sorted((names[k], c) for k, c in d.items() if c != 0)), rhs) for d, rhs, tag in L.rows]
    rows += [(((nm, 1),), 0) for nm in names if nm[0] == 'd']
    return names, rows


def vstr(nm): return ','.join(str(x) for x in nm)


def float_support(names, rows):
    idx = {nm: k for k, nm in enumerate(names)}; m = len(rows); n = len(names)
    At = np.zeros((n + 1, m))
    for r, (terms, rhs) in enumerate(rows):
        for nm, c in terms: At[idx[nm], r] = c
        At[n, r] = rhs
    beq = np.zeros(n + 1); beq[n] = 1
    res = linprog(np.ones(m), A_eq=At, b_eq=beq, bounds=[(0, None)] * m, method='highs-ds')
    if res.status != 0: return None
    return [r for r in range(m) if res.x[r] > 1e-9]


def nullspace(names, rows, S):
    """exact null space of the matrix (variables x rows of S); returns list of vectors over S"""
    used = sorted({nm for r in S for nm, c in rows[r][0]})
    M = [[Fr(0)] * len(S) for _ in used]; ui = {nm: k for k, nm in enumerate(used)}
    for j, r in enumerate(S):
        for nm, c in rows[r][0]: M[ui[nm]][j] = Fr(c)
    piv = []; rr = 0
    for col in range(len(S)):
        p = next((i for i in range(rr, len(M)) if M[i][col] != 0), None)
        if p is None: continue
        M[rr], M[p] = M[p], M[rr]; pv = M[rr][col]; M[rr] = [x / pv for x in M[rr]]
        for i in range(len(M)):
            if i != rr and M[i][col] != 0:
                f = M[i][col]; M[i] = [x - f * y for x, y in zip(M[i], M[rr])]
        piv.append(col); rr += 1
        if rr == len(M): break
    free = [c for c in range(len(S)) if c not in piv]
    vecs = []
    for f in free:
        v = [Fr(0)] * len(S); v[f] = Fr(1)
        for i, pc in enumerate(piv): v[pc] = -M[i][f]
        vecs.append(v)
    return vecs


def primal_infeasible(names, rows, S):
    idx = {nm: k for k, nm in enumerate(names)}
    A = np.zeros((len(S), len(names))); b = np.zeros(len(S))
    for i, r in enumerate(S):
        for nm, c in rows[r][0]: A[i, idx[nm]] = -c
        b[i] = -rows[r][1]
    res = linprog(np.zeros(len(names)), A_ub=A, b_ub=b, bounds=[(None, None)] * len(names), method='highs')
    return res.status == 2


def make(A):
    names, rows = system(A)
    S = float_support(names, rows)
    if S is None: return None
    vecs = nullspace(names, rows, S)
    if len(vecs) != 1:                       # not a vertex: deletion filter to an irreducible subsystem
        for r in list(S):
            T = [x for x in S if x != r]
            if primal_infeasible(names, rows, T): S = T
        vecs = nullspace(names, rows, S)
        if len(vecs) != 1: return None
    v = vecs[0]
    if all(x <= 0 for x in v): v = [-x for x in v]
    if not all(x >= 0 for x in v): return None
    den = lcm(*[x.denominator for x in v]); y = [int(x * den) for x in v]
    cert = [(y[j], rows[r][1], rows[r][0]) for j, r in enumerate(S) if y[j] > 0]
    return cert


def check(A, cert):
    names, rows = system(A); allowed = set(rows)
    tot = {}; rhs = 0
    for y, b, terms in cert:
        if y <= 0 or (terms, b) not in allowed: return False
        rhs += y * b
        for nm, c in terms: tot[nm] = tot.get(nm, 0) + y * c
    return rhs > 0 and all(v == 0 for v in tot.values())


def parse(fh):
    cur = None
    for ln in fh:
        p = ln.split()
        if not p: continue
        if p[0] == 'H': cur = (int(p[1]), [])
        elif p[0] == 'E': yield cur
        else:
            terms = []
            for t in p[2:]:
                c, nm = t.split(':'); q = nm.split(',')
                terms.append(((q[0],) + tuple(int(x) for x in q[1:]), int(c)))
            cur[1].append((int(p[0]), int(p[1]), tuple(sorted(terms))))


def code_blocks(codes):
    import hyp_aux
    U = dict(enumerate(codes)); B = hyp_aux.blocks_codes(U, list(U))
    return {codes[k]: B[k] for k in U}


if __name__ == '__main__' and sys.argv[1] in ('makec', 'checkc'):
    # 7-arrangements given by canonical codes (one per line); certificate header 'H code nrows'
    if sys.argv[1] == 'makec':
        codes = [x.split()[0] for x in sys.stdin if x.strip()]; B = code_blocks(codes)
        for c in codes:
            cert = make(B[c])
            if cert is None or not check(B[c], cert): print('FAIL', c, file=sys.stderr); continue
            print('H', c, len(cert))
            for y, b, terms in cert: print(y, b, ' '.join(f'{co}:{vstr(nm)}' for nm, co in terms))
            print('E', flush=True)
    else:
        certs = []; cur = None
        for ln in sys.stdin:
            p = ln.split()
            if not p: continue
            if p[0] == 'H': cur = (p[1], [])
            elif p[0] == 'E': certs.append(cur)
            else:
                terms = []
                for t in p[2:]:
                    co, nm = t.split(':'); q = nm.split(',')
                    terms.append(((q[0],) + tuple(int(x) for x in q[1:]), int(co)))
                cur[1].append((int(p[0]), int(p[1]), tuple(sorted(terms))))
        B = code_blocks([c for c, _ in certs])
        for c, cert in certs: print('OK' if check(B[c], cert) else 'BAD', c)
    sys.exit(0)

if __name__ == '__main__':
    mode = sys.argv[1]; n = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    if mode == 'make':
        ids = [int(x.split()[0]) for x in sys.stdin if x.strip()]
        B = hyp_lp.blocks(ids, n)
        for i in ids:
            cert = make(B[i])
            if cert is None or not check(B[i], cert):
                print('FAIL', i, file=sys.stderr); continue
            print('H', i, len(cert))
            for y, b, terms in cert: print(y, b, ' '.join(f'{c}:{vstr(nm)}' for nm, c in terms))
            print('E', flush=True)
            print('ok', i, len(cert), max(y for y, _, _ in cert), file=sys.stderr)
    else:
        certs = list(parse(sys.stdin)); B = hyp_lp.blocks([i for i, _ in certs], n); bad = 0
        for i, cert in certs:
            ok = check(B[i], cert)
            if ok: print(n, i, 'hyp')
            else: bad += 1; print('BAD', i, file=sys.stderr)
        print(f'{len(certs) - bad} verified, {bad} bad', file=sys.stderr)
