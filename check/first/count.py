"""Exact count of arrangements of n pseudocircles (or circles) in the plane from
the list of connected arrangements on the sphere with their automorphism groups.

Strategy (see the paper, Section 3):
  plane connected class  = (sphere arrangement S, outer face f) / Aut(S)
  arbitrary plane arr.   = multiset of 'items'; item = connected plane class
                           with each inner face filled by an arbitrary plane arr.
  Counted with Burnside's lemma; mirror images identified via
  total_unoriented = (oriented + achiral) / 2.

usage: python3 count.py NMAX [excluded_ids_file]
   excluded file: lines "n idx" of sphere arrangements (0-based line index in
   data/aut_n.txt) to exclude (non-circularizable).
"""
import sys
from fractions import Fraction
from collections import defaultdict

NMAX = int(sys.argv[1])
excl = set()
if len(sys.argv) > 2:
    for ln in open(sys.argv[2]):
        if ln.strip():
            a, b = ln.split()[:2]
            excl.add((int(a), int(b)))
D = NMAX + 1


def cycles(perm, skip):
    seen = set([skip]); out = []
    for i in range(len(perm)):
        if i in seen:
            continue
        c = 0; j = i
        while j not in seen:
            seen.add(j); j = perm[j]; c += 1
        out.append(c)
    return tuple(sorted(out))


def terms_of(F, groups):
    """unoriented and oriented term dicts for one sphere arrangement"""
    unor = defaultdict(Fraction); ori = defaultdict(Fraction)
    done = set()
    for f in range(F):
        if f in done:
            continue
        orbit = {g[1][f] for g in groups}
        done |= orbit
        stab = [g for g in groups if g[1][f] == f]
        rot = [g for g in stab if g[0] == 1]
        achiral = len(rot) < len(stab)
        for o, p in stab:
            if o == 1:
                unor[('R', cycles(p, f))] += Fraction(1, len(stab))
            else:
                cyc = cycles(p, f)
                assert all(c <= 2 for c in cyc)
                unor[('M', cyc.count(1), cyc.count(2))] += Fraction(1, len(stab))
        w = Fraction(1, len(rot)) if achiral else Fraction(2, len(stab))
        for o, p in rot:
            ori[('R', cycles(p, f))] += w
    return unor, ori


# aggregated term coefficients per n
UN = [defaultdict(Fraction) for _ in range(D)]
OR = [defaultdict(Fraction) for _ in range(D)]
# n = 1: single circle; one inner face, group {id, reflection}
if (1, 0) not in excl:
    UN[1][('R', (1,))] += Fraction(1, 2); UN[1][('M', 1, 0)] += Fraction(1, 2)
    OR[1][('R', (1,))] += 1
nconn = [0] * D
nconn_plane_unor = [Fraction(0)] * D
for n in range(2, D):
    cache = {}
    for idx, ln in enumerate(open(f'data/aut_{n}.txt')):
        if (n, idx) in excl:
            continue
        nconn[n] += 1
        x = list(map(int, ln.split()))
        F, A = x[0], x[1]
        key = tuple(x)
        if key not in cache:
            groups = []
            pos = 2
            for _ in range(A):
                groups.append((x[pos], x[pos + 1:pos + 1 + F])); pos += 1 + F
            cache[key] = terms_of(F, groups)
            if len(cache) > 200000:
                cache.clear()
        u, o = cache[key]
        for k, v in u.items():
            UN[n][k] += v
        for k, v in o.items():
            OR[n][k] += v


def mul(a, b):
    r = [Fraction(0)] * D
    for i, x in enumerate(a):
        if x:
            for j in range(D - i):
                r[i + j] += x * b[j]
    return r


def sub(a, k):  # a(x^k)
    r = [Fraction(0)] * D
    for i in range(0, D):
        if i * k < D:
            r[i * k] = a[i]
    return r


def pw(a, e):
    r = [Fraction(0)] * D; r[0] = Fraction(1)
    for _ in range(e):
        r = mul(r, a)
    return r


def exp_series(L):
    E = [Fraction(0)] * D; E[0] = Fraction(1)
    for m in range(1, D):
        E[m] = sum(k * L[k] * E[m - k] for k in range(1, m + 1)) / m
    return E


def evalterms(T, n, Fo, Fa):
    tot = [Fraction(0)] * D
    for key, w in T[n].items():
        if key[0] == 'R':
            t = [Fraction(0)] * D; t[0] = Fraction(1)
            for c in key[1]:
                t = mul(t, sub(Fo, c))
        else:
            t = mul(pw(Fa, key[1]), pw(sub(Fo, 2), key[2]))
        for i in range(D):
            tot[i] += w * t[i]
    sh = [Fraction(0)] * D
    for i in range(D - n):
        sh[i + n] = tot[i]
    return sh


Fo = [Fraction(1)] + [Fraction(0)] * NMAX
Fa = Fo[:]
for it in range(D + 1):
    Io = [Fraction(0)] * D; Iu = [Fraction(0)] * D
    for n in range(1, D):
        a = evalterms(OR, n, Fo, Fa); b = evalterms(UN, n, Fo, Fa)
        Io = [x + y for x, y in zip(Io, a)]; Iu = [x + y for x, y in zip(Iu, b)]
    Ia = [2 * u - o for u, o in zip(Iu, Io)]
    Lo = [Fraction(0)] * D; La = [Fraction(0)] * D
    for k in range(1, D):
        so = sub(Io, k); sa = sub(Ia, k)
        so2 = sub(Io, 2 * k); sa2 = sub(Ia, 2 * k)
        for i in range(D):
            Lo[i] += so[i] / k
            La[i] += sa[i] / k + (so2[i] - sa2[i]) / (2 * k)
    Fo = exp_series(Lo); Fa = exp_series(La)

# connected plane classes (unoriented) = items with empty fillings
for n in range(1, D):
    cu = sum(UN[n].values()); co = sum(OR[n].values())
    tot_u = (Fo[n] + Fa[n]) / 2
    print(f"n={n}: connected sphere={nconn[n] if n > 1 else 1}  connected plane (mirror-identified)={cu}  "
          f"oriented total={Fo[n]}  TOTAL (mirror-identified)={tot_u}")
