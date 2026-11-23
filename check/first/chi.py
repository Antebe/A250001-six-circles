"""chi: chirality filter for the plane-frame cases.
Three chords i, j, k of circle c, pairwise non-interleaved, each cutting off a cap that misses the other two ("triangle triple").
The part of disc c outside the three caps lies in the simplicial cone {f_i, f_j, f_k > 0} of plane c, f_x = tau_x a_x h_x
(a_x = side of the other chords' endpoints wrt circle x), so the cyclic order of the caps on c is the orientation of that cone:
     O_T(c; i,j,k) = eps * tau_c * sign det[h_c, f_i, f_j, f_k]       (eps = +-1 global: mirror image)
with circle orientations made coherent.  A case (order, tau) violating this for every eps cannot hold a realization of T."""
import itertools, os, numpy as np
MIXED = os.environ.get('MIXED', '0') == '1'     # (cap, interleaved pair) triples: NOT sound as implemented, 2 of 150 true drawings violate it


def coherent(A):
    """u[c] = +-1 so that the cyclic lists C[c], reversed when u[c] = -1, are coherently oriented; None if impossible"""
    N = A['N']; C = A['C']; X = A['X']; S = {k: (1 if v > 0 else -1) for k, v in A['S'].items()}; rel = {}
    def enter(c, v, o):                       # does c enter the + side of o when passing v forward?  None if unknown
        L = C[c]; n = len(L); p = L.index(v)
        for d in range(1, n):
            w = L[(p + d) % n]
            if o in X[w]:
                break
            return S[(w, o)]
        for d in range(1, n):
            w = L[(p - d) % n]
            if o in X[w]: return None
            return -S[(w, o)]
        return None
    for v, (i, j) in X.items():
        a = enter(i, v, j); b = enter(j, v, i)
        if a is None or b is None: continue
        r = -a * b                             # coherent orientation: one enters, the other leaves
        if rel.setdefault((min(i, j), max(i, j)), r) != r: return None
    u = {0: 1}; todo = [0]
    while todo:
        x = todo.pop()
        for (i, j), r in rel.items():
            if x in (i, j):
                y = j if x == i else i
                if y not in u: u[y] = u[x] * r; todo.append(y)
                elif u[y] != u[x] * r: return None
    return u if len(u) == N else None


def triples(A):
    """[(c, i, j, k, sign)] : sign = O_T * u_c * a_i a_j a_k for the triangle triples"""
    u = coherent(A)
    if u is None: return None
    out = []; X = A['X']; S = {k: (1 if v > 0 else -1) for k, v in A['S'].items()}
    for c, L in A['C'].items():
        lab = [next(x for x in X[v] if x != c) for v in L]
        for i, j, k in itertools.combinations(sorted(set(lab)), 3):
            seq = [x for x in lab if x in (i, j, k)]
            col = [x for t, x in enumerate(seq) if x != seq[t - 1]]
            if len(col) == 5 and MIXED:               # one cap x and an interleaved pair: x x y z y z  ->  cell sides in order (x, y, z)
                x = next(t for t in (i, j, k) if any(seq[q] == t and seq[q - 1] == t for q in range(6)))
                q = next(q for q in range(6) if seq[q] == x and seq[q - 1] == x); col = [x, seq[(q + 1) % 6], seq[(q + 2) % 6]]
            if len(col) != 3: continue
            o = 1 if col in ([i, j, k], [j, k, i], [k, i, j]) else -1
            a = 1
            cap = col[0] if len(set(seq[q] == seq[q - 1] for q in range(6))) > 1 and sum(seq[q] == seq[q - 1] for q in range(6)) == 1 else None
            for x in (i, j, k):                       # side of x holding the cell: read at a vertex of a chord not interleaved with x
                y = (cap if x != cap else col[1]) if cap is not None else (j if x == i else i)
                v = next(v for v in L if y in X[v]); a *= S[(v, x)]
            out.append((c, i, j, k, o * u[c] * a))
    return out


def passes(tr, H, tau):
    """tr from triples(); H 6x4 planes; True if one eps fits all triples"""
    vals = {s * tau[c] * tau[i] * tau[j] * tau[k] * (1 if np.linalg.det(H[[c, i, j, k]]) > 0 else -1) for c, i, j, k, s in tr}
    return len(vals) <= 1


def idet(M):
    """exact determinant of a small integer matrix"""
    if len(M) == 1: return M[0][0]
    return sum((-1) ** c * M[0][c] * idet([r[:c] + r[c + 1:] for r in M[1:]]) for c in range(len(M)) if M[0][c])


def passes_exact(tr, Fr, tau):
    """as passes(), planes of the symbolic frame at the integer chamber point g = (1,2,3,5), exact arithmetic
    (every 4x4 minor of the frame is +-(a sum of consecutive gaps), so its sign is constant on the chamber)"""
    from pcert import peval
    H = [[int(peval(p, [1, 2, 3, 5])) for p in row] for row in Fr.H]; vals = set()
    for c, i, j, k, s in tr:
        d = idet([H[c], H[i], H[j], H[k]]); assert d != 0
        vals.add(s * tau[c] * tau[i] * tau[j] * tau[k] * (1 if d > 0 else -1))
    return len(vals) <= 1


def cases(A, T):
    """pcert.cases(T) restricted to the cases that pass the chirality filter"""
    import pcert
    tr = triples(A); assert tr is not None
    for case in pcert.cases(T):
        if passes_exact(tr, case[3], case[1]): yield case
