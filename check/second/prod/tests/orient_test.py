"""orient_test: Lemma 1 of the orientation rules, tested exactly.  Six random rational points on the unit circle, read counterclockwise,
labelled by a pattern; f_x = the affine function of the line through the two x-points, positive at the ends of the chord used by the rule;
sign det(f_x, f_y, f_z) (rows (c, a, b) of c + a xi + b eta) must be +1 for x x y y z z and x x y z y z; for x y y x z z both signs occur."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import random
from fractions import Fraction as F
def pt(t):                         # rational point of the unit circle, parameter t (angle increases with t on (-inf, inf))
    return ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))
def line(p, q):                    # f(z) = c + a z0 + b z1 vanishing at p, q
    a, b = q[1] - p[1], p[0] - q[0]; c = -(a * p[0] + b * p[1]); return (c, a, b)
def ev(f, z): return f[0] + f[1] * z[0] + f[2] * z[1]
def det3(m): return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0]) + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
rng = random.Random(3); res = {'R1': set(), 'R2': set(), 'xyyxzz': set()}; n = 0
for _ in range(20000):
    ts = sorted(F(rng.randint(-10**6, 10**6), rng.randint(1, 10**4)) for _ in range(6))
    if len(set(ts)) < 6: continue
    P = [pt(t) for t in ts]                     # increasing t = counterclockwise order (angle 2 atan t)
    for pat, seq, ref in (('R1', 'xxyyzz', {'x': 'y', 'y': 'x', 'z': 'x'}), ('R2', 'xxyzyz', {'x': 'y', 'y': 'x', 'z': 'x'}), ('xyyxzz', 'xyyxzz', {'x': 'z', 'y': 'z', 'z': 'x'})):
        for r in range(6):                       # every rotation of the pattern
            s = seq[r:] + seq[:r]; pos = {c: [P[i] for i in range(6) if s[i] == c] for c in 'xyz'}
            fs = []
            for c in 'xyz':
                f = line(*pos[c]); e = pos[ref[c]][0]
                if ev(f, e) < 0: f = tuple(-v for v in f)
                fs.append(f)
            d = det3(fs); res[pat].add(1 if d > 0 else (-1 if d < 0 else 0)); n += 1
print('configurations', n, {k: sorted(v) for k, v in res.items()})
