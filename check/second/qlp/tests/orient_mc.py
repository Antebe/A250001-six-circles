"""orient_mc.py N SEED -- Monte-Carlo test of Lemma 10.2 / ORIENTATION_RULES.md Lemma 2 on the round sphere, independent of all maps and frames.
Random caps (centre n, angular radius rho) with a random chosen side (tau = +1: the cap); H_c(w, x) = n.x - cos(rho) w; every circle c is run with its
chosen side on the left seen from outside; for every triple of circles crossing c whose six ends on c have the pattern  x x y y z z  (R1) or
x x y z y z  (R2) in this run, a_t = side (+1 in the chosen disc) of an end of a chord that does not cross t, and
    s = sign det[tau_c H_c, a_x tau_x H_x, a_y tau_y H_y, a_z tau_z H_z].
Lemma 2: s is the same number for all triples of all circles of all configurations.  Configurations with near-degenerate data are skipped."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, math, itertools
import numpy as np


def run(N, seed):
    rng = np.random.default_rng(seed); vals = {1: {}, 2: {}}; nconf = 0; skipped = 0
    for _ in range(N):
        n = rng.normal(size=(6, 3)); n /= np.linalg.norm(n, axis=1)[:, None]; rho = rng.uniform(0.3, 2.8, size=6); tau = rng.choice([1, -1], size=6)
        H = np.hstack([-np.cos(rho)[:, None], n])                      # coordinates (w, x1, x2, x3)
        ok = True; res = []
        for c in range(6):
            e1 = np.cross(n[c], [1.0, 0, 0] if abs(n[c][0]) < 0.9 else [0, 1.0, 0]); e1 /= np.linalg.norm(e1); e2 = np.cross(n[c], e1)
            pc = math.cos(rho[c]) * n[c]; s = math.sin(rho[c])
            ev = []
            for x in range(6):
                if x == c: continue
                A = s * n[x] @ e1; B = s * n[x] @ e2; C = math.cos(rho[x]) - math.cos(rho[c]) * n[x] @ n[c]; R = math.hypot(A, B)
                if abs(abs(C) - R) < 1e-7: ok = False; break
                if abs(C) < R:
                    ph = math.atan2(B, A); d = math.acos(C / R)
                    for th in (ph - d, ph + d): ev.append(((tau[c] * th) % (2 * math.pi), x, th))
            if not ok: break
            ev.sort()
            if any(ev[k + 1][0] - ev[k][0] < 1e-7 for k in range(len(ev) - 1)): ok = False; break
            lab = [x for _, x, _ in ev]; pt = {}
            for _, x, th in ev: pt.setdefault(x, pc + s * (math.cos(th) * e1 + math.sin(th) * e2))
            for xyz in itertools.combinations(sorted(set(lab)), 3):
                q = [o for o in lab if o in xyz]; adj = [q[t] == q[t - 1] for t in range(6)]
                if sum(adj) == 3: x, y, z = [q[t] for t in range(6) if not adj[t]]; kind = 1
                elif sum(adj) == 1: t = adj.index(True); x = q[t]; y, z = q[(t + 1) % 6], q[(t + 2) % 6]; kind = 2
                else: continue
                use = {x: y, y: x, z: x}; F = [tau[c] * H[c]]
                for t_ in (x, y, z):
                    v = pt[use[t_]]; side = np.sign(tau[t_] * (H[t_][0] + H[t_][1:] @ v))
                    if abs(H[t_][0] + H[t_][1:] @ v) < 1e-9: ok = False
                    F.append(side * tau[t_] * H[t_])
                d = np.linalg.det(np.array(F))
                if abs(d) < 1e-9: ok = False
                res.append((kind, int(np.sign(d))))
        if not ok: skipped += 1; continue
        nconf += 1
        for kind, sg in res: vals[kind][sg] = vals[kind].get(sg, 0) + 1
    return nconf, skipped, vals


if __name__ == '__main__':
    nconf, skipped, vals = run(int(sys.argv[1]), int(sys.argv[2]))
    print('configurations', nconf, 'skipped', skipped, 'R1 signs', vals[1], 'R2 signs', vals[2])
