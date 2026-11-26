"""subdiv: polynomial Farkas certificates (pcert) with subdivision of the chamber cone of the sixth plane.
A subcone is given by a nonnegative integer 4x4 matrix M (columns = generators in g coordinates): g = M g', g' > 0.
Each open case is bisected along its longest edge until certified or the depth budget is exhausted.
usage: subdiv.py DG DL maxdepth < ids      prints per id: cases, leaves certified, leaves failed"""
import sys, itertools, time, os
from fractions import Fraction
import numpy as np, hyp_lp
sys.path.insert(0, 'work_qlp'); import qlp, pcert
from ptwise import NFrame


class SFrame(pcert.Frame):
    def __init__(s, order, nlam, M):
        base = pcert.Frame(6, order, 0)
        s.N = 6; s.ng = 4; s.nv = 4 + nlam; s.one = {(): 1}
        s.vscale = [sum(M[i][j] for i in range(4)) for j in range(4)]
        row = []
        for p in base.H[5]:
            q = {}
            for k, v in p.items():
                (i, _), = k
                for j in range(4):
                    if M[i][j]: q[((j, 1),)] = q.get(((j, 1),), 0) + v * M[i][j]
            row.append({k: v for k, v in q.items() if v})
        s.H = base.H[:5] + [row]; s.X = {}
        for tri in itertools.combinations(range(6), 3):
            Mx = [s.H[t] for t in tri]
            s.X[tri] = [{k: v * (-1) ** l for k, v in pcert.det3([[Mx[r][c] for c in range(4) if c != l] for r in range(3)]).items()} for l in range(4)]


def split(M):
    """bisect the longest edge (generators normalised to coordinate sum 1)"""
    cols = [[M[i][j] for i in range(4)] for j in range(4)]
    nrm = [[Fraction(x, sum(c)) for x in c] for c in cols]
    edges = list(itertools.combinations(range(4), 2))
    unit = [j for j in range(4) if sum(1 for x in cols[j] if x) == 1]
    if VSPLIT and len(unit) == 1: edges = [e for e in edges if unit[0] not in e]      # cone at a chamber vertex: narrow the approach directions
    a, b = max(edges, key=lambda ab: sum((x - y) ** 2 for x, y in zip(nrm[ab[0]], nrm[ab[1]])))
    sa, sb = sum(cols[a]), sum(cols[b])
    mid = [x * sb + y * sa for x, y in zip(cols[a], cols[b])]
    from math import gcd
    g = 0
    for x in mid: g = gcd(g, x)
    mid = [x // g for x in mid]
    out = []
    for r in (a, b):
        c2 = [list(c) for c in cols]; c2[r] = mid
        out.append([[c2[j][i] for j in range(4)] for i in range(4)])
    return out


EXACT = os.environ.get('EXACT') == '1'; STAT = {'exact': 0, 'inexact': 0}
if EXACT: import exact
VSPLIT = int(os.environ.get('VSPLIT', '0'))
CHI = int(os.environ.get('CHI', '0'))               # 1: only the cases passing the chirality filter (chi.py)
import chi
LAST = [None, None, 0]; DEADLINE = [float('inf')]; TMAX = float(os.environ.get('TMAX', '0'))
CERTDIR = os.environ.get('CERTDIR', '')
NSCREEN = int(os.environ.get('NSCREEN', '8'))
D2 = int(os.environ.get('D2', '6'))      # from this depth on also try degree DG + 2
I4 = [[int(i == j) for j in range(4)] for i in range(4)]


ESC = int(os.environ.get('ESC', '0'))      # 1: when a certificate LP fails, retry with unrestricted multipliers (OWN off), lambda-degree DL then DL + 1
ESTAT = {'own': 0, 'full': 0, 'full+1': 0}


def certify(F, rows, dg, DL, mode=None):
    """pcert.certify with escalation of the multiplier class.  mode None: own first, then escalate (pointwise use);
    mode 0: own only; mode k > 0: unrestricted multipliers, lambda-degree DL + k - 1 only.  LASTESC[0] = mode that succeeded"""
    LASTESC[0] = 0
    if mode is None or mode == 0:
        r = pcert.certify(F, rows, dg, DL)
        if r[0] == 0 or mode == 0 or not ESC or not pcert.OWN: ESTAT['own'] += r[0] == 0; return r
    own, tl = pcert.OWN, os.environ.get('TL'); pcert.OWN = False; os.environ['TL'] = os.environ.get('TLESC', '120')
    try:
        for k in ((1, 2) if mode is None else (mode,)):
            r2 = pcert.certify(F, rows, dg, DL + k - 1)
            if r2[0] == 0: ESTAT['full' if k == 1 else 'full+1'] += 1; LASTESC[0] = k; return r2
    finally:
        pcert.OWN = own
        if tl is None: del os.environ['TL']
        else: os.environ['TL'] = tl
    return r if mode is None else r2


LASTESC = [0]
XSTAT = {'vertex': 0, 'interior': 0}


def exactify(F, rows, dg, DL, sol):
    """exact certificate from a float one.  First the vertex solution on its support; if that support carries no exact solution
    (near-degenerate LPs on thin cones), a point with many multipliers bounded away from 0 on the rows of the support, then on all rows"""
    cert = exact.rationalize(F, rows, sol)
    if cert is not None and exact.check(F, rows, cert): XSTAT['vertex'] += 1; return cert
    if os.environ.get('INTERIOR', '1') != '1' or pcert.OWN is False: return None
    why = exact.WHY[0]; R = {m for (m, mu), x in sol}
    for only, dl in ((R, 1e-4), (R, 1e-6), (R, 1e-2), (None, 1e-4)):
        st, _, _, sol2 = pcert.certify(F, rows, dg, DL, only=only, interior=dl)
        if st != 0: continue
        cert = exact.rationalize(F, rows, sol2)
        if cert is not None and exact.check(F, rows, cert): XSTAT['interior'] += 1; return cert
    exact.WHY[0] = why
    return None


def prove_case(order, nlam, rows, DG, DL, maxdepth, log=None):
    stack = [(I4, 0)]; done = 0; fail = []; rng = np.random.default_rng(7)
    for t in range(NSCREEN):                       # cheap screen: random points of the chamber must be certified pointwise
        gs = np.exp(rng.normal(size=4) * 2)
        if certify(NFrame(order, nlam, gs), rows, 0, DL)[0] != 0: LAST[:] = ['screen', gs, 0]; return 0, [I4], False
    while stack:
        M, d = stack.pop()
        if time.time() > DEADLINE[0]: LAST[:] = ['time', None, d]; return done, [M], False
        ctr = np.array(M, float); ctr = (ctr / ctr.sum(axis=0)).mean(axis=1)
        if certify(NFrame(order, nlam, ctr), rows, 0, DL)[0] != 0: LAST[:] = ['centre', ctr, d]; return done, [M], False      # no certificate even at the centre point
        cmode = LASTESC[0]                             # the cone uses the multiplier class its centre needed
        F = SFrame(order, nlam, M); st = 2
        for dg in ([DG] if d < D2 else [DG + int(x) for x in os.environ.get('DGX', '0,2').split(',')]):
            st, _, _, sol = certify(F, rows, dg, DL, cmode)
            if st == 0 and EXACT:
                cert = exactify(F, rows, dg, DL, sol)
                if cert is None: st = 9; STAT['inexact'] += 1; os.environ.get('V') == '2' and print('   inexact depth', d, 'dg', dg, exact.WHY[0], flush=True)
                else: STAT['exact'] += 1
            if st == 0: break
        if os.environ.get('V') == '3': print('   cone depth', d, 'dg', dg, 'status', st, 'mode', cmode, exact.WHY[0] if st == 9 else '', 'ctr', [float(f'{x:.3g}') for x in ctr], 'M', str(M).replace(' ', ''), flush=True)
        if st == 0:
            done += 1
            if log is not None: log.append((M, dg, cert if EXACT else None))
            continue
        if d >= maxdepth: fail.append(M); LAST[:] = ['depth', ctr, d]
        else: stack += [(c, d + 1) for c in split(M)]
        if len(fail) > int(os.environ.get('MAXFAIL', '0')): return done, fail, False
    return done, fail, not fail


if __name__ == '__main__':
    DG, DL, MD = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    ids = [int(x.split()[0]) for x in sys.stdin if x.strip()]; B = hyp_lp.blocks(ids, 6)
    if os.environ.get('PERM'):                       # relabel the circles: old circle c becomes PERM[c] (choice of gauge: circles 0..4 are the frame, 5 is free)
        p = [int(x) for x in os.environ['PERM'].split(',')]; assert sorted(p) == list(range(6))
        for i in ids: A = B[i]; A['C'] = {p[c]: L for c, L in A['C'].items()}; A['X'] = {v: (p[a], p[b]) for v, (a, b) in A['X'].items()}; A['S'] = {(v, p[o]): s for (v, o), s in A['S'].items()}
    for i in ids:
        T = qlp.tdata(B[i]); t0 = time.time(); res = []; allok = True; dump = []
        if TMAX: DEADLINE[0] = t0 + TMAX
        for order, tau, bits, Fr, rows in (chi.cases(B[i], T) if CHI else pcert.cases(T)):
            log = []; done, fail, ok = prove_case(order, Fr.nv - 4, rows, DG, DL, MD, log)
            res.append((done, len(fail))); allok &= ok
            dump.append({'order': list(order), 'tau': list(tau), 'bits': list(bits), 'nlam': Fr.nv - 4, 'nrows': len(rows),
                         'cones': [{'M': M, 'cert': [[m, [list(x) for x in mu], str(c)] for m, mu, c in cert]} for M, dg, cert in log if cert is not None]})
            if not ok and os.environ.get('V') != '1': break
        if allok and EXACT and CERTDIR:
            import json, gzip
            with gzip.open(f'{CERTDIR}/{i}.json.gz', 'wt') as f: json.dump({'id': i, 'perm': os.environ.get('PERM', ''), 'ncs': os.environ.get('NCS', ''), 'ncw': os.environ.get('NCW', '1'), 'vsplit': VSPLIT, 'chi': CHI * (2 if chi.MIXED else 1), 'cases': dump}, f)
        print(i, 'PROVED' if allok else 'open', 'cases', len(res), res, f'{time.time() - t0:.0f}s', *((LAST[0], 'esc', dict(ESTAT)) if ESC else ()), *(('xact', dict(XSTAT)) if EXACT else ()), *(('at', [float(f'{x:.3g}') for x in LAST[1]], 'd', LAST[2]) if not allok and len(LAST) > 2 and LAST[1] is not None else ()), flush=True)
