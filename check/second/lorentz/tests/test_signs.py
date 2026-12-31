"""test_signs.py -- every sign that the lorentz checkers assume for an arrangement must hold in a true drawing.

For each test arrangement with a drawing in data/wit_6.txt:
  * my map from the code (arr.py) and the map of the drawing (geo.py) are matched by ALL map isomorphisms;
  * for each isomorphism the true vectors c_k (disc = side without the face left of dart 0), p_v are formed;
  * checked against the truth:  the side bits of every face (arr.py), and every atom of
      (1) my base table (signs.py, sigma = -1, the normalisation of the certificates) and
      (2) the repository's base table (bfp_signs.known_signs + the ip_base rule of lbfp_check.py, on the output of
          angdump3), if a dump is given;
    inner products must agree exactly, brackets up to one global sign per drawing; my theory also predicts that
    global sign (sigma_true = -o, o = +1 if the isomorphism keeps the counterclockwise order of the plane).
Determinants: float64 Leibniz sums with the error bound 1e-12 * permanent(|M|) (true error < 4e-15 * permanent),
arb balls (256 bits, from the exact dyadic data) where the float value is not clear.
usage: test_signs.py IDS_FILE WIT_SUBSET_FILE [REPO_DUMP]  (WIT_SUBSET: lines of wit_6.txt for these ids)
"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, os, itertools
import numpy as np
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import arr, signs, geo
from geo import A as AR

DATA = SIX + '/check/work/data'
PERMS = [(p, signs.parity(p)) for p in itertools.permutations(range(4))]


def lorentz(u, w):
    return u[0] * w[0] + u[1] * w[1] + u[2] * w[2] - u[3] * w[3]


def det_signs(vecs_f, vecs_a, keys):
    """keys: list of 4-tuples of element indices; returns list of (sign or 0-consistent marker)"""
    K = np.array(keys, dtype=np.int64)
    M = vecs_f[K]                      # m x 4(cols) x 4(coords)
    det = np.zeros(len(K)); per = np.zeros(len(K))
    for p, s in PERMS:
        t = M[:, 0, p[0]] * M[:, 1, p[1]] * M[:, 2, p[2]] * M[:, 3, p[3]]
        det += s * t; per += np.abs(t)
    out = []
    for m in range(len(K)):
        if abs(det[m]) > 1e-12 * per[m]:
            out.append(1 if det[m] > 0 else -1)
        elif abs(det[m]) <= 1e-9 * per[m]:
            out.append('z?')            # consistent with 0 (decided below if needed)
        else:
            out.append(None)
    return out, det, per


def arb_det(cols):
    tot = AR(0)
    for p, s in PERMS:
        t = cols[0][p[0]] * cols[1][p[1]] * cols[2][p[2]] * cols[3][p[3]]
        tot = tot + t if s > 0 else tot - t
    return tot


def repo_tables(dumpfile):
    sys.path.insert(0, SIX + '/check/first')
    saved = sys.stdin
    sys.argv = sys.argv[:1]
    import angle_cert3 as ac
    from bfp_signs import known_signs
    out = {}
    with open(dumpfile) as f:
        sys.stdin = f
        for Ad in ac.blocks():
            N = Ad['N']; X = Ad['X']; S = Ad['S']; n = N + len(X)
            masks = {mk for (_, mk, _) in Ad['F']}
            crossing = {tuple(sorted(ij)) for ij in X.values()}
            def ip_base(e, f):                 # verbatim from lbfp_check.check
                if e >= N and f >= N: return 0 if e == f else -1
                if e < N and f >= N:
                    v = f - N; return 0 if e in X[v] else (-1 if S[(v, e)] == 1 else 1)
                if e == f: return 1
                if (e, f) in crossing: return None
                q = {((mk >> e) & 1, (mk >> f) & 1) for mk in masks}
                return 1 if ((1, 1) in q and (0, 0) in q) else -1
            sig = {('B',) + k: s for k, s in known_signs(Ad).items()}
            for e in range(n):
                for f in range(e, n):
                    s = ip_base(e, f)
                    if s is not None: sig[('I', e, f)] = s
            out[Ad['id']] = sig
    sys.stdin = saved
    return out


def main():
    ids = [int(l.split()[0]) for l in open(sys.argv[1]) if l.strip()]
    wit = {}
    for l in open(sys.argv[2]):
        f = l.split()
        if f and int(f[0]) not in wit:
            wit[int(f[0])] = f[1:]
    rep = repo_tables(sys.argv[3]) if len(sys.argv) > 3 else {}
    codes = arr.load_codes(DATA + '/arr_6.txt')
    stats = dict(arr=0, iso=0, atoms_mine=0, atoms_repo=0, brackets=0, ips=0, faces=0, viol=0, undecided=0,
                 skipped=0, arb=0, zero_checked=0, sigma_pred_ok=0)
    for idx in ids:
        if idx not in wit:
            stats['skipped'] += 1; print(idx, 'no drawing'); continue
        vals = [Fraction(float(x)) for x in wit[idx]]
        circ = [(vals[3 * k], vals[3 * k + 1], vals[3 * k + 2]) for k in range(len(vals) // 3)]
        R = arr.Arr(codes[idx])
        try:
            D = geo.Drawing(circ)
        except geo.Undecided as e:
            stats['skipped'] += 1; print(idx, 'drawing undecided', e); continue
        isos = geo.isomorphisms(R.V, R.tw, D)
        if not isos:
            stats['skipped'] += 1; print(idx, 'DRAWING DOES NOT REALISE THE CODE'); continue
        stats['arr'] += 1
        mine = signs.base_signs(R, -1)
        tabs = [('mine', mine)] + ([('repo', rep[idx])] if idx in rep else [])
        N, V = R.N, R.V
        n = N + V
        bad_here = 0
        for phi, o in isos:
            stats['iso'] += 1
            psi = {}
            for d in range(4 * V):
                psi.setdefault(R.cid[d], set()).add(D.dart_circle[phi[d]])
            assert all(len(s) == 1 for s in psi.values())
            psi = {k: s.pop() for k, s in psi.items()}
            # face 0: sector between darts 0 and ccw(0) at code vertex 0
            d1, d2 = phi[0], phi[arr.ccw(0)]
            f0in = {k: D.sector_side(d1, d2, psi[k]) for k in range(N)}
            # sides of all faces
            for f, cyc in enumerate(R.faces):
                d = cyc[0]
                e1, e2 = phi[d], phi[arr.ccw(d)]
                for k in range(N):
                    inD = D.sector_side(e1, e2, psi[k]) != f0in[k]     # D_k = side without face 0
                    stats['faces'] += 1
                    if inD != bool((R.side[f] >> k) & 1):
                        bad_here += 1; print(idx, 'VIOLATION face side', f, k)
            # true vectors
                    pass
            va = []
            for e in range(n):
                if e < N:
                    c = D.cvec(psi[e])
                    s = -1 if f0in[e] else 1
                    va.append([AR(s * x) for x in c])
                else:
                    va.append(D.null(phi[4 * (e - N)] >> 2))
            vf = np.array([[float(x.mid()) for x in vv] for vv in va])
            sigma_true = None
            for name, tab in tabs:
                bkeys = [k for k in tab if k[0] == 'B']
                ikeys = [k for k in tab if k[0] == 'I']
                # inner products, exact sign
                for k in ikeys:
                    e, f = k[1], k[2]
                    val = lorentz(va[e], va[f])
                    want = tab[k]
                    stats['ips'] += 1
                    if want == 0:
                        if not val.contains(0):
                            bad_here += 1; print(idx, name, 'VIOLATION', k, 'should be 0')
                        continue
                    try:
                        got = geo.sgn(val)
                    except geo.Undecided:
                        stats['undecided'] += 1; print(idx, name, 'undecided', k); continue
                    if got != want:
                        bad_here += 1; print(idx, name, 'VIOLATION', k, 'true', got, 'table', want)
                out, det, per = det_signs(vf, va, [k[1:] for k in bkeys])
                for m, k in enumerate(bkeys):
                    want = tab[k]; got = out[m]
                    stats['brackets'] += 1
                    if got is None or (got == 'z?' and want != 0):
                        stats['arb'] += 1
                        val = arb_det([va[e] for e in k[1:]])
                        try:
                            got = geo.sgn(val)
                        except geo.Undecided:
                            if want == 0:
                                got = 'z?'
                            else:
                                stats['undecided'] += 1; print(idx, name, 'undecided bracket', k); continue
                    if want == 0:
                        if got != 'z?':
                            bad_here += 1; print(idx, name, 'VIOLATION', k, 'should be 0, true', got)
                        else:
                            stats['zero_checked'] += 1
                        continue
                    if sigma_true is None:
                        sigma_true = got * want
                    if got * want != sigma_true:
                        bad_here += 1; print(idx, name, 'VIOLATION', k, 'true', got, 'table', want, 'global', sigma_true)
                stats['atoms_' + name] += len(tab)
            # theory: the true sign equals sigma = -o times the table of sigma = -1 ... i.e. table(-1) * sigma_true
            # sigma_true (factor between true and table with sigma=-1) must be -o * -1 = o
            if sigma_true == o:
                stats['sigma_pred_ok'] += 1
            else:
                print(idx, 'global sign', sigma_true, 'orientation flag', o, 'NOT as predicted')
        stats['viol'] += bad_here
        print(idx, 'isos', len(isos), 'violations', bad_here, flush=True)
    print('STATS', stats)


if __name__ == '__main__':
    main()
