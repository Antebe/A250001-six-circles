"""kernel.py: the integer vector m (unique up to a factor) with G m = 0 for a sparse integer matrix G with up to about 10,000 columns, in seconds instead of minutes.
One elimination modulo a prime of 22 bits in floating point (all numbers stay below 2^53), then the solution modulo p^2, p^3, .. by lifting (Dixon), then the common denominator.
Nothing here has to be trusted: solve() tests the result, and the checker does it again with its own rows (holds)."""
import math, time, flint, numpy as np, scipy.sparse as sp

P = 4194301                                                                                 # a prime just below 2^22:  512 P^2 < 2^53
W, V, LIMB = 64, 256, 20                                                                    # the widths of the blocks of the elimination and of the substitution;  bits of a part of a large integer


def red(X):
    """X mod P for |X| < 2^53, in place;  the result can be a little outside of 0 .. P - 1"""
    q = X * (1 / P); np.floor(q, out=q); q *= P; X -= q; return X


def eliminate(M):
    """M (r x n, residues) is replaced by its factors;  (rows, columns, free columns): M[:k][:, columns] = L U (L has the diagonal 1) after the rows were put in this order"""
    r, n = M.shape; rows = np.arange(r); piv, free = [], []; k = 0
    for a in range(0, n, W):
        b = min(n, a + W); C = M[k:, a:b].copy(); own = []; L = np.zeros((r - k, b - a))      # the panel: this block of columns, the rows that have no pivot yet
        for j in range(b - a):
            i = len(own); c = C[:, j].copy()
            for h in range(1, i): c[h] = (c[h] - L[h, :h] @ c[:h]) % P
            c[i:] = (c[i:] - L[i:, :i] @ c[:i]) % P; nz = np.flatnonzero(c[i:]); C[:, j] = c
            if not len(nz): free.append(a + j); continue
            h = i + nz[0]
            if h != i: C[[i, h]] = C[[h, i]]; L[[i, h]] = L[[h, i]]; M[[k + i, k + h], b:] = M[[k + h, k + i], b:]; M[[k + i, k + h], :a] = M[[k + h, k + i], :a]; rows[[k + i, k + h]] = rows[[k + h, k + i]]
            L[i + 1:, i] = C[i + 1:, j] * pow(int(C[i, j]), -1, P) % P; C[i + 1:, j] = L[i + 1:, i]; own.append(j)
        M[k:, a:b] = C; w = len(own); piv += [a + j for j in own]
        if b < n and w:
            for i in range(1, w): M[k + i, b:] = (M[k + i, b:] - L[i, :i] @ M[k:k + i, b:]) % P
            T = M[k:k + w, b:]; c = np.flatnonzero(T.any(axis=0)); T = T[:, c]; Z = w + np.flatnonzero(L[w:, :w].any(axis=1)); full = len(c) > .7 * (n - b)     # the columns are in the order of their entries, so much of this is 0 at first
            for h in (Z[i:i + 512] for i in range(0, len(Z), 512)):
                if full: M[k + h, b:] = red(M[k + h, b:] - L[h, :w] @ M[k:k + w, b:])
                else: M[np.ix_(k + h, b + c)] = red(M[np.ix_(k + h, b + c)] - L[h, :w] @ T)
        k += w
    return rows[:k], piv, free


def small_inverse(T, lower):
    """the inverse of a triangular block mod P"""
    n = len(T); X = np.eye(n)
    for i in (range(n) if lower else range(n - 1, -1, -1)):
        s = slice(0, i) if lower else slice(i + 1, n); X[i] = (X[i] - T[i, s] @ X[s]) % P
        if not lower: X[i] = X[i] * pow(int(T[i, i]), -1, P) % P
    return X


class Factors:
    def __init__(s, F):
        n = len(F); s.n = n; s.c = [(a, min(n, a + V)) for a in range(0, n, V)]
        s.L = [(a, e, small_inverse(F[a:e, a:e], True), F[e:, a:e].copy()) for a, e in s.c]; s.U = [(a, e, small_inverse(F[a:e, a:e], False), F[:a, a:e].copy()) for a, e in reversed(s.c)]

    def solve(s, y):
        for a, e, I, F in s.L: y[a:e] = red(I @ y[a:e]); y[e:] = red(y[e:] - F @ y[a:e])
        for a, e, I, F in s.U: y[a:e] = red(I @ y[a:e]); y[:a] = red(y[:a] - F @ y[a:e])
        return y


def limbs(X):
    """the parts of the integers X (object or int64) to the base 2^LIMB, with their signs"""
    X = np.asarray(X, object); g = np.where(X < 0, -1, 1).astype(np.int64); X = abs(X); out = []
    while True:
        out.append((X & (2 ** LIMB - 1)).astype(np.int64) * g); X = X >> LIMB
        if not X.any(): return out


def divide(b):
    """(b // P, b mod P) for the integers sum b[k] 2^(LIMB k)"""
    r = np.zeros(len(b[0]), np.int64); q = [None] * len(b)
    for k in range(len(b) - 1, -1, -1): t = (r << LIMB) + b[k]; q[k] = t // P; r = t - q[k] * P
    return q, r


def number(X):
    """[sum X[i][j] P^i for all j] of a list of int64 vectors"""
    return [flint.fmpz_poly(v)(P) for v in np.array(X).T.tolist()]


def digits(m): return math.ceil(max(m).bit_length() * .30103)


def fraction(x, M):
    """the fraction p / q = x mod M with the smallest p^2 + q^2 or so"""
    B = math.isqrt(M); a, b, u, v = M, x % M, 0, 1
    while b > B: k, c = divmod(a, b); a, b, u, v = b, c, v, u - k * v
    return (b, v) if v > 0 else (-b, -v)


def solve(G, log=lambda *a: None, most=20000, values=None):
    """(m > 0, ''), (m >= 0, 'zeros') or (None, the reason);  values: G has the numbers k = 1, 2, .. of its entries values[k - 1] (integers of any size)"""
    t0 = time.time(); G = G.tocsr().copy(); G.sum_duplicates(); G.eliminate_zeros(); G = G[np.flatnonzero(np.diff(G.indptr))]; n = G.shape[1]; big = G.data.astype(object) if values is None else np.array([int(values[k - 1]) for k in G.data], object)
    M = np.zeros(G.shape); ro = np.repeat(np.arange(G.shape[0]), np.diff(G.indptr)); M[ro, G.indices] = (big % P).astype(float); o = np.argsort(np.bincount(G.indices, minlength=n), kind='stable'); M = M[:, o]
    rows, piv, free = eliminate(M); log(f'    kernel: {G.shape[0]} x {n}, rank {len(piv)} {time.time() - t0:.1f}s')
    if len(free) != 1: return None, f'rank {len(piv)} of {n}'
    if n == 1: return [1], ''
    F = Factors(M[:len(piv)][:, piv]); del M; f = o[free[0]]; J = o[piv]; part = [sp.csr_matrix((v, G.indices, G.indptr), shape=G.shape)[rows].tocsc() for v in limbs(big)]; H = [Q[:, J].tocsr() for Q in part]; b = [-Q[:, [f]].toarray().ravel() for Q in part] + [np.zeros(n - 1, np.int64)] * 2
    log(f'    kernel: factors, {len(H)} parts {time.time() - t0:.1f}s'); X = []; at = 40; R = np.random.default_rng(1).integers(1, 2 ** 20, n - 1)
    while len(X) * 6.62 < 2 * most:
        while len(X) < at:
            _, y = divide(b); y = F.solve(y.astype(float)).astype(np.int64) % P; b = [v - H[k] @ y if k < len(H) else v for k, v in enumerate(b)]; b, r = divide(b); X.append(y)
            if r.any(): return None, 'lifting'
        q = flint.fmpz(P) ** len(X); u, d = fraction(int(number([[int(R @ y)] for y in X])[0]), int(q))
        if max(abs(u), d).bit_length() * 2 + 60 < q.bit_length():                             # shorter than a random fraction: the common denominator, because the combination R is random
            Z = number(X); den = d
            for _ in range(20):
                z = [v * den % q for v in Z]; z = [v - q if 2 * v > q else v for v in z]; bad = [v for v in z if abs(v).bit_length() + 30 > q.bit_length() - den.bit_length()]
                if not bad: break
                u, d = fraction(int(bad[0]), int(q)); log('    kernel: another factor of the denominator')
                if d == 1 or max(abs(u), d).bit_length() * 2 + 60 > q.bit_length(): break
                den *= d
            if not bad:
                m = [0] * n; m[f] = int(den)
                for j, v in zip(J, z): m[j] = int(v)
                g = math.gcd(*m); m = [v // g for v in m]; log(f'    kernel: {len(X)} steps, {digits(m)} digits {time.time() - t0:.1f}s')
                if any(sum(int(v) * m[c] for c, v in zip(G.indices[a:e], big[a:e])) for a, e in zip(G.indptr, G.indptr[1:])): return None, 'rows'
                log(f'    kernel: tested {time.time() - t0:.1f}s'); return (m, '' if min(m) else 'zeros') if min(m) >= 0 else (None, f'{sum(v < 0 for v in m)} negative')
        at = at * 5 // 4 + 1
    return None, 'digits'
