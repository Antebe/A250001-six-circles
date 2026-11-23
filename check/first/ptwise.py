"""pointwise version: sixth plane numeric (sampled in each consistent chamber); certificate polynomial in lambda only.
usage: ptwise.py DL nsamp < ids      prints per id: cases, and per case how many samples got a certificate"""
import sys, itertools, time, numpy as np, hyp_lp
sys.path.insert(0, 'work_qlp'); import qlp, pcert


class NFrame(pcert.Frame):
    def __init__(s, order, nlam, g):
        sym = pcert.Frame(6, order, 0)
        s.N = 6; s.nv = nlam; s.ng = 0; s.one = {(): 1}
        z = ()
        s.H = [[({z: 1} if c == r else {}) for c in range(4)] for r in range(4)] + [[{z: 1}] * 4]
        s.H.append([{z: pcert.peval(p, list(g))} for p in sym.H[5]])
        s.X = {}
        for tri in itertools.combinations(range(6), 3):
            M = [s.H[t] for t in tri]
            s.X[tri] = [{k: v * (-1) ** l for k, v in pcert.det3([[M[r][c] for c in range(4) if c != l] for r in range(3)]).items()} for l in range(4)]
    def Hnum(s, g): return np.array([[pcert.peval(p, []) for p in row] for row in s.H])
    def Xnum(s, tri, g): return np.array([pcert.peval(p, []) for p in s.X[tri]])


import os
SIG = float(os.environ.get("SIG", "1.5")); FAST = os.environ.get("FAST") == "1"
if __name__ == "__main__":
  DL = int(sys.argv[1]); NS = int(sys.argv[2]); ids = [int(x.split()[0]) for x in sys.stdin if x.strip()]; B = hyp_lp.blocks(ids, 6)
  for i in ids:
      T = qlp.tdata(B[i]); t0 = time.time(); res = []; rng = np.random.default_rng(1)
      nlam = sum(2 if pcert.VERT else (1 if vs[0] == vs[1] else 0) for vs in T['pairs'].values())
      for order, tau, bits, Fr, rows in pcert.cases(T):
          ok = 0
          for s in range(NS):
              g = np.exp(rng.normal(size=4) * SIG); F = NFrame(order, Fr.nv - 4, g)
              r = pcert.describe(T, F, g, tau, dict(zip([p for p, vs in sorted(T['pairs'].items()) if all(vs[0][k] != vs[1][k] for k in vs[0])], bits)))
              if r is None: ok += 1; continue
              st, n, ne, sol = pcert.certify(F, r[0], 0, DL); ok += st == 0
              if FAST and st != 0: break
          res.append(ok)
          if FAST and ok < NS: break
      print(i, B[i]['V'], 'nlam', nlam, 'cases', len(res), 'certified samples per case', res, f'{time.time() - t0:.0f}s', flush=True)
