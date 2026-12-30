"""linalg: a strictly positive vector in the kernel of a sparse integer matrix.  Written for this review.
The vector is found by exact linear algebra (python-flint) on n - 1 equations that are independent modulo a prime; whatever way it
is found, verify() checks A m = 0 in integers and m > 0, and only that check counts."""
import random
from math import gcd, lcm
import flint

P61 = 2305843009213693951      # 2^61 - 1, a prime


def verify(E, m):
    """E: {equation: [(column, int)]}; m: list of ints. True iff all m > 0 and every equation sums to 0"""
    return all(x > 0 for x in m) and all(sum(c * m[n] for n, c in L) == 0 for L in E.values())


def positive_kernel(E, n, seed=1):
    """(m, 'ok') with A m = 0 and m > 0 verified exactly, or (None, reason)"""
    if n == 1: return ([1], 'ok') if verify(E, [1]) else (None, 'single column does not vanish')
    L = [l for l in E.values() if l]; p = P61
    At = flint.nmod_mat(n, len(L), [0] * (n * len(L)), p)        # transposed: column j = equation j
    for j, l in enumerate(L):
        for a, c in l: At[a, j] = (int(At[a, j]) + c) % p
    R, rk = At.rref()
    if rk != n - 1: return None, f'rank {rk} of {n} columns modulo p (kernel of dimension {n - rk})'
    piv = []; j = 0
    for a in range(rk):
        while int(R[a, j]) == 0: j += 1
        piv.append(j); j += 1
    rows = [L[j] for j in piv]                                   # n - 1 equations, independent modulo p
    Arows = flint.nmod_mat(rk, n, [0] * (rk * n), p)
    for r, l in enumerate(rows):
        for a, c in l: Arows[r, a] = (int(Arows[r, a]) + c) % p
    R2, rk2 = Arows.rref(); assert rk2 == rk
    pivc = []; j = 0
    for a in range(rk2):
        while int(R2[a, j]) == 0: j += 1
        pivc.append(j); j += 1
    free = next(c for c in range(n) if c not in set(pivc))
    keep = [c for c in range(n) if c != free]; pos = {c: k for k, c in enumerate(keep)}
    Mx = [[0] * (n - 1) for _ in rows]; b = [[0] for _ in rows]
    for r, l in enumerate(rows):
        for a, c in l:
            if a == free: b[r][0] -= c
            else: Mx[r][pos[a]] += c
    x = flint.fmpz_mat(Mx).solve(flint.fmpz_mat(b))               # m_free = 1; exact rational solution
    vals = [None] * n; vals[free] = flint.fmpq(1)
    for k, c in enumerate(keep): vals[c] = flint.fmpq(x[k, 0])
    D = 1
    for v in vals: D = lcm(D, int(v.q))
    m = [int(v.p) * (D // int(v.q)) for v in vals]; g = 0
    for z in m: g = gcd(g, z)
    m = [z // g for z in m]
    if all(z < 0 for z in m): m = [-z for z in m]
    if not all(z > 0 for z in m): return None, 'the kernel vector is not positive'
    if not verify(E, m): return None, 'the kernel vector does not solve all equations'
    return m, 'ok'
