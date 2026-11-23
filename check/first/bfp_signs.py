"""Known bracket signs for the rank-4 configuration (circle vectors c_k, vertex null vectors p_v) of a circle arrangement.

Elements: 0..N-1 = c_k, N+v = p_v.  Brackets [e1 e2 e3 e4] = det of the four vectors in R^{3,1} coordinates; all signs are
relative to a global orientation sigma (sigma = sign det[c_k, p_a, p_b, p_d] for consecutive vertices a,b,d of C_k).
Rules (inside of C_k = {p : <p,c_k> < 0}):
 R1  a in C_i x C_j, b the other point:  s_ab = sign[c_i c_j p_a p_b] = +1 iff T(a,i) = 1  (X(a) = (i,j));
     [c_i c_j p_a X] = kappa <p_a,X>, kappa = -s_ab:  X vertex -> s_ab;  X = c_k -> s_ab if a inside C_k else -s_ab.
 R2  a,b,d on C_k:  [p_a p_b p_d X] = kappa <c_k,X>, kappa = -cyc_k(a,b,d):
     X = c_k -> -cyc;  X vertex v: on C_k -> 0, inside -> +cyc, outside -> -cyc;  X = c_m non-crossing: nested -> -cyc, disjoint -> +cyc.
Any bracket with a repeated element is 0.  Returns dict sorted-4-tuple -> +1/-1/0 (unknown brackets absent).
"""
import itertools

def perm_parity(seq):
    s = 1; seq = list(seq)
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]: s = -s
    return s

def known_signs(A):
    N = A['N']; X = A['X']; S = A['S']; T = A['T']
    other = {}
    for v, ij in X.items():
        for w, kl in X.items():
            if w != v and set(kl) == set(ij): other[v] = w
    masks = {mk for (_, mk, _) in A['F']}
    def nested(i, j):
        q = {((mk >> i) & 1, (mk >> j) & 1) for mk in masks}
        return (1, 1) in q and (0, 0) in q
    crossing = {tuple(sorted(ij)) for ij in X.values()}
    pos = {k: {v: t for t, v in enumerate(cyc)} for k, cyc in A['C'].items()}
    oncirc = {v: set(ij) for v, ij in X.items()}
    out = {}
    def put(tup, s):
        key = tuple(sorted(tup)); s *= perm_parity(tup)
        if key in out and out[key] != s: raise ValueError(f'rule clash {tup} {out[key]} {s}')
        out[key] = s
    els = list(range(N + len(X)))
    # R1
    for a, (i, j) in X.items():
        b = other[a]; sab = 1 if T[(a, i)] == 1 else -1
        for x in els:
            if x in (i, j, N + a): continue
            if x >= N: s = sab
            else: s = sab if S[(a, x)] == 1 else -sab
            put((i, j, N + a, x), s)
    # R2
    for k, cyc in A['C'].items():
        L = len(cyc)
        for a, b, d in itertools.combinations(cyc, 3):
            ta, tb, td = pos[k][a], pos[k][b], pos[k][d]
            cy = 1 if (tb - ta) % L < (td - ta) % L else -1
            for x in els:
                if x in (N + a, N + b, N + d): continue
                if x == k: s = -cy
                elif x < N:
                    if tuple(sorted((k, x))) in crossing: continue
                    s = -cy if nested(k, x) else cy
                else:
                    v = x - N
                    if k in oncirc[v]: s = 0
                    else: s = cy if S[(v, k)] == 1 else -cy
                put((N + a, N + b, N + d, x), s)
    return out
