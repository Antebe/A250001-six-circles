"""signs.py -- the signs of atoms that the mathematics of Section 8 gives for every drawing of an arrangement.

Atoms:  ('B', e1, e2, e3, e4) with e1 < e2 < e3 < e4: the determinant of the four vectors in this order;
        ('I', e, f) with e <= f: the Lorentz product <x_e, x_f>.
Elements e < N are the circle vectors c_e (unit, D_e = {p : <p, c_e> < 0}), e = N + v the future null vector p_v.

Derivation (my own, see REVIEW.md, section 'Sign rules'):
  inner products:  <p_u, p_v> < 0 (u != v), <p_v, p_v> = 0;  <p_v, c_k> = 0 / < 0 / > 0 for v on / inside / outside k;
                   <c_k, c_k> = 1;  non-crossing k, m: <c_k, c_m> > 1 if the discs are nested, < -1 otherwise.
  R1 (Lemma 8.1(b)):  a, b the crossings of i < j:  [c_i c_j p_a y] = lam_a <p_a, y>,  sign lam_a = sigma * tau(a),
                   tau(a) = +1 iff curve i, run with D_i on its left, enters D_j at a.
  R2 (Lemma 8.1(c)):  a, b, d on curve k:  [p_a p_b p_d y] = kap <c_k, y>,  sign kap = sigma * cyc_k(a, b, d),
                   cyc = +1 iff a, b, d follow each other in the direction with D_k on the left.
  sigma = +1 if the counterclockwise order of the code agrees with the orientation of the sphere given by the
  outer normal (determinant convention: columns = the vectors in the coordinates x1..x4), sigma = -1 otherwise.
  Both rules have the SAME sigma (proved in REVIEW.md, checked on real drawings by test_signs.py).
"""
from itertools import combinations


def parity(seq):
    s = 1
    seq = list(seq)
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
            elif seq[i] == seq[j]:
                return 0
    return s


def ip_signs(R):
    N, V = R.N, R.V
    n = N + V
    sg = {}
    for e in range(n):
        for f in range(e, n):
            if f < N:
                if e == f:
                    s = 1
                elif (e, f) in R.crossing:
                    continue                     # not given by the map
                else:
                    s = 1 if R.nested(e, f) else -1
            elif e < N:
                v = f - N
                if e in R.on[v]:
                    s = 0
                else:
                    s = -1 if R.vin[(v, e)] else 1
            else:
                s = 0 if e == f else -1
            sg[('I', e, f)] = s
    return sg


def bracket_signs(R, sigma):
    N, V = R.N, R.V
    n = N + V
    out = {}

    def put(tup, s):
        key = ('B',) + tuple(sorted(tup))
        s = s * parity(tup)
        if key in out and out[key] != s:
            raise ValueError('two rules give different signs for %s' % (key,))
        out[key] = s

    # R1
    for (i, j), (a0, b0) in R.pair_vertices.items():
        for a in (a0, b0):
            tau = 1 if R.enters[(a, i)] else -1
            lam = sigma * tau
            for x in range(n):
                if x in (i, j, N + a):
                    continue
                if x >= N:
                    s = -lam                      # <p_a, p_x> < 0
                else:
                    s = -lam if R.vin[(a, x)] else lam
                put((i, j, N + a, x), s)
    # R2
    for k in range(N):
        for a, b, d in combinations(R.order[k], 3):
            kap = sigma * R.cyc(k, a, b, d)
            for x in range(n):
                if x in (N + a, N + b, N + d):
                    continue
                if x < N:
                    if x == k:
                        s = kap
                    elif (min(k, x), max(k, x)) in R.crossing:
                        continue
                    else:
                        s = kap if R.nested(k, x) else -kap
                else:
                    v = x - N
                    if k in R.on[v]:
                        s = 0
                    else:
                        s = -kap if R.vin[(v, k)] else kap
                put((N + a, N + b, N + d, x), s)
    return out


def base_signs(R, sigma):
    d = ip_signs(R)
    d.update(bracket_signs(R, sigma))
    return d
