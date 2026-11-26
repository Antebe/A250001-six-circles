"""exact: turn a float LP certificate of pcert.certify into an exact rational one and check it.
A certificate for (frame, rows) is a list of (m, mu, c): row index, multiplier monomial, rational c > 0, with
    sum c * s_m * mu * M_m(g, lambda) = 0   identically (M_m = the 10 coefficient polynomials of row m),
only inequality rows (s_m = +-1).  check() recomputes the identity with Fractions from the rows alone."""
import sys
from fractions import Fraction
import flint
sys.path.insert(0, 'work_qlp'); import pcert


def rowpolys(Fr, row):
    s, va, vb = row
    x = pcert.vec_poly(Fr, va); y = x if vb is va or vb == va else pcert.vec_poly(Fr, vb)
    M = []
    for a, b in pcert.IDX:
        p = pcert.pmul(x[a], y[b])
        if a != b: p = pcert.padd(p, pcert.pmul(x[b], y[a]))
        M.append(p)
    return s, M


def column(Fr, rows, m, mu, cache):
    if m not in cache: cache[m] = rowpolys(Fr, rows[m])
    s, M = cache[m]; assert s in (1, -1)
    return {(e, pcert.mmul(k, mu)): Fraction(s * v) for e, p in enumerate(M) for k, v in p.items()}


WHY = ['']


def rationalize(Fr, rows, sol):
    """sol: [((m, mu), float)] from pcert.certify.  returns [(m, mu, Fraction)] or None"""
    cache = {}; cols = [column(Fr, rows, m, mu, cache) for (m, mu), x in sol]
    keys = {}
    for c in cols:
        for k in c: keys.setdefault(k, len(keys))
    nr = len(keys) + 1; ns = len(cols)
    A = flint.fmpq_mat(nr, ns + 1)
    for j, c in enumerate(cols):
        for k, v in c.items(): A[keys[k], j] = flint.fmpq(v.numerator, v.denominator)
        A[nr - 1, j] = 1
    A[nr - 1, ns] = 1
    R, rank = A.rref()
    piv = []; r = 0
    for j in range(ns + 1):
        if r < rank and R[r, j] != 0: piv.append(j); r += 1
    if ns in piv: WHY[0] = 'infeasible on support (%d cols, rank %d)' % (ns, rank); return None
    val = [None] * ns; pset = set(piv); tot = sum(Fraction(float(x)) for _, x in sol)
    for j in range(ns):
        if j not in pset: val[j] = Fraction(float(sol[j][1])) / tot
    for r, j in enumerate(piv):
        q = lambda z: Fraction(int(z.p), int(z.q))
        val[j] = q(R[r, ns]) - sum(q(R[r, f]) * val[f] for f in range(ns) if f not in pset and R[r, f] != 0)
    if any(v < 0 for v in val): WHY[0] = 'negative: %d free of %d, min %.2e, min float %.2e' % (ns - len(piv), ns, float(min(val)), min(x for _, x in sol)); return None
    return [(m, mu, v) for ((m, mu), x), v in zip(sol, val) if v]


def check(Fr, rows, cert):
    """exact identity check, independent of the LP assembly"""
    tot = {}; cache = {}; pos = Fraction(0)
    for m, mu, c in cert:
        if c <= 0: return False
        pos += c
        for k, v in column(Fr, rows, m, mu, cache).items():
            t = tot.get(k, 0) + c * v
            if t: tot[k] = t
            else: tot.pop(k, None)
    return pos > 0 and not tot
