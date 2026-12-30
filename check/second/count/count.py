"""My own count of all arrangements in the plane from the connected ones on the sphere (Burnside), with exact rationals.
I(x): items (a connected arrangement K with an outer face, and contents in its bounded faces) up to orientation-preserving homeomorphisms,
W(x) = multisets of items; Ia, Wa: the classes equal to their mirror image.  a(n) = (w_n + wa_n) / 2."""
import sys
from fractions import Fraction as Fr
from collections import defaultdict
N = 6

def read_auts(fn):
    maps = []; cur = None
    for l in open(fn):
        f = l.split()
        if f[0] == 'M': cur = {'idx': int(f[1]), 'V': int(f[2]), 'F': int(f[3]), 'auts': []}; maps.append(cur)
        else: cur['auts'].append((int(f[1]), list(map(int, f[2:]))))
    return maps

def drawn_set(n):
    canon = [l.split()[0] for l in open(f'canon_{n}.txt')]; h2i = {h: i for i, h in enumerate(canon)}; S = set()
    for l in open(f'dcanon_{n}.txt'):
        idx, src, name, h = l.rstrip('\n').split(';')
        if h2i.get(h) == int(idx): S.add(int(idx))
    return S

def mul(a, b):
    c = [Fr(0)] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j > N: break
                c[i + j] += x * y
    return c

def subst(a, k):      # a(x^k)
    c = [Fr(0)] * (N + 1)
    for i, x in enumerate(a):
        if i * k <= N: c[i * k] = x
    return c

def exp_series(a):    # exp of a series with a[0] = 0
    assert a[0] == 0
    e = [Fr(0)] * (N + 1); e[0] = Fr(1)
    for n in range(1, N + 1): e[n] = sum(Fr(k) * a[k] * e[n - k] for k in range(1, n + 1)) / n
    return e

def terms(kinds):
    """kinds: list of (k, Gplus_size, [cycle types of the elements of G+], [cycle types of the reflections]) for each oriented class of a connected plane arrangement, with multiplicity"""
    I = [Fr(0)] * (N + 1); Ia = [Fr(0)] * (N + 1); W = [Fr(0)] * (N + 1); Wa = [Fr(0)] * (N + 1); W[0] = Wa[0] = Fr(1)
    for rnd in range(N + 2):        # fixed point: coefficient n of I needs W below n
        I = [Fr(0)] * (N + 1); Ia = [Fr(0)] * (N + 1)
        xW = [Fr(0)] + W[:N]; xWa = [Fr(0)] + Wa[:N]
        for n in range(N + 1): I[n] += xW[n]; Ia[n] += xWa[n]          # a single circle
        for k, mult, gp, rot, refl in kinds:
            for lst, tgt, m in ((rot, I, mult), (refl, Ia, 1)):
                if not lst: continue
                acc = [Fr(0)] * (N + 1)
                for cyc, isrefl in lst:
                    p = [Fr(0)] * (N + 1); p[0] = Fr(1)
                    for ln, cnt in cyc.items():
                        base = subst(Wa if (isrefl and ln % 2 == 1) else W, ln)
                        for _ in range(cnt): p = mul(p, base)
                    for n in range(N + 1): acc[n] += p[n]
                for n in range(N + 1 - k): tgt[n + k] += m * acc[n] / gp
        s = [Fr(0)] * (N + 1)
        for j in range(1, N + 1):
            sj = subst(I, j)
            for n in range(N + 1): s[n] += sj[n] / j
        W2 = exp_series(s)
        sa = [Fr(0)] * (N + 1)
        for j in range(1, N + 1):
            a1 = subst(Ia, j); i2 = subst(I, 2 * j); a2 = subst(Ia, 2 * j)
            for n in range(N + 1): sa[n] += a1[n] / j + (i2[n] - a2[n]) / (2 * j)
        Wa2 = exp_series(sa)
        if W2 == W and Wa2 == Wa: break
        W, Wa = W2, Wa2
    return I, Ia, W, Wa

def kinds_of(maps, k, keep=None):
    out = []
    for M in maps:
        if keep is not None and M['idx'] not in keep: continue
        F = M['F']; auts = M['auts']
        pres = [fp for o, fp in auts if o]; rev = [fp for o, fp in auts if not o]
        chiral = (len(rev) == 0)
        # orbits of faces under Aut+
        seen = [False] * F
        for f in range(F):
            if seen[f]: continue
            orbit = {fp[f] for fp in pres}
            for g in orbit: seen[g] = True
            stab_p = [fp for fp in pres if fp[f] == f]; stab_r = [fp for fp in rev if fp[f] == f]
            def cyc(fp):
                c = defaultdict(int); done = set([f])
                for g in range(F):
                    if g in done: continue
                    ln = 0; h = g
                    while h not in done: done.add(h); h = fp[h]; ln += 1
                    c[ln] += 1
                return dict(c)
            out.append((k, 2 if chiral else 1, len(stab_p), [(cyc(fp), False) for fp in stab_p], [(cyc(fp), True) for fp in stab_r]))
    return out

if __name__ == '__main__':
    allm = {n: read_auts(f'auts_{n}.txt') for n in (2, 3, 4, 5)}
    d5 = drawn_set(5); d4 = drawn_set(4); d3 = drawn_set(3)
    print('drawn: n=3', len(d3), 'n=4', len(d4), 'n=5', len(d5), 'not drawn n=5:', sorted(set(range(984)) - d5))
    for name, keep5 in (('pseudocircles', None), ('circles', d5)):
        kinds = []
        for n in (2, 3, 4): kinds += kinds_of(allm[n], n)
        kinds += kinds_of(allm[5], 5, keep5)
        I, Ia, W, Wa = terms(kinds)
        a = [(W[n] + Wa[n]) / 2 for n in range(N + 1)]
        print(name, 'all arrangements with components of at most 5 circles, n = 0..6:', [str(x) for x in a], ' oriented:', [str(x) for x in W])
