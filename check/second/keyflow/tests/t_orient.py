# calibration of orient.py on real drawings: v must be constant per type over all quadruples of all drawings (same model)
import sys, os, random, collections, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, kf, sim, orient
from t_motion import load_wit
L = [int(l.split(None, 1)[0]) for l in open(kf.REPO + '/data/wit_6.txt')]
random.Random(5).shuffle(L); ids = L[:3000]
W = load_wit(ids); cnt = collections.Counter(); per = collections.Counter()
for i in ids:
    P = sim.from_drawing(W[i]); A, sep = P.arrangement()
    vals = collections.defaultdict(set)
    for typ, (c, x, y, z), e in orient.quads(A):
        d = np.linalg.det(P.H[[c, x, y, z]]); v = (1 if d > 0 else -1) * e
        cnt[(typ, v)] += 1; vals[typ].add(v)
    per[tuple(sorted((t, tuple(sorted(v))) for t, v in vals.items()))] += 1
print(cnt); print(per)
