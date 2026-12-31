"""drawing.py -- a stored drawing (6 circles in the plane) as an arrangement map, and an isomorphism onto the map of a code.
Uses the independent helper ../../tools/geom.py (rigorous: exact integers for crossing/disjoint, ball arithmetic for the
cyclic orders, an order is accepted only if all balls are disjoint).  Everything else here is mine."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys
from fractions import Fraction
sys.path.insert(0, SIX + '/check/second/tools')
import geom
from arr import opp, cw, ccw


def circles_exact(vals):
    """floats as strings -> exact rationals (x, y, r) and the integer scaling used by geom"""
    fr = [Fraction(float(s)) for s in vals]
    D = 1
    for f in fr: D = max(D, f.denominator)
    iv = [int(f * D) for f in fr]; assert all(Fraction(a, D) == f for a, f in zip(iv, fr))
    n = len(fr) // 3
    return [tuple(fr[3 * k: 3 * k + 3]) for k in range(n)], [tuple(iv[3 * k: 3 * k + 3]) for k in range(n)]


class DMap:
    """map of a drawing: darts 4v..4v+3 counterclockwise in the plane; at a crossing where circle i enters the disc of j (both run
    counterclockwise, disc = interior):  [j fwd, i fwd, j bwd, i bwd]  (t_i is counterclockwise from t_j); where i leaves j: [i fwd, j fwd, i bwd, j bwd]."""
    def __init__(self, icirc):
        seq, why = geom.seqs(icirc)
        if seq is None: raise ValueError('geom: ' + why)
        n = len(icirc); vid = {}; V = 0
        def vkey(a, b, t):          # crossing of a and b where a enters (t='E') or leaves (t='L') the disc of b
            return (a, b, t) if a < b else (b, a, 'L' if t == 'E' else 'E')
        for a in range(n):
            for b, t in seq[a]:
                k = vkey(a, b, t)
                if k not in vid: vid[k] = V; V += 1
        self.V = V; self.vkey = {v: k for k, v in vid.items()}
        def dart(a, b, t, fwd):
            k = vkey(a, b, t); v = vid[k]; i, j, tt = k        # tt: does i (smaller) enter j here?
            if tt == 'E': base = {j: 0, i: 1}                   # [j fwd, i fwd, j bwd, i bwd]
            else: base = {i: 0, j: 1}                           # [i fwd, j fwd, i bwd, j bwd]
            return 4 * v + base[a] + (0 if fwd else 2)
        tw = [-1] * (4 * V)
        for a in range(n):
            L = seq[a]
            for s in range(len(L)):
                (b, t), (b2, t2) = L[s], L[(s + 1) % len(L)]
                x = dart(a, b, t, True); y = dart(a, b2, t2, False)
                assert tw[x] < 0 and tw[y] < 0; tw[x] = y; tw[y] = x
        assert all(x >= 0 for x in tw)
        self.tw = tw; self.seq = seq
        self.circ_of_dart = [None] * (4 * V)
        for v, (i, j, tt) in self.vkey.items():
            order = [j, i, j, i] if tt == 'E' else [i, j, i, j]
            for m in range(4): self.circ_of_dart[4 * v + m] = order[m]
        self.fwd = [m < 2 for v in range(V) for m in range(4)]       # darts 0,1 forward (counterclockwise), 2,3 backward


def isomorphism(D, A):
    """dart bijection phi: drawing darts -> darts of A (arr.Arr) with phi(tw x) = tw phi(x) and phi(ccw x) = ccw^o phi(x), o = +-1.
    returns (phi, o) or None"""
    V = D.V
    if V != A.V: return None
    def rot(d, m): return (d & ~3) | ((d + m) & 3)
    for y0 in range(4 * V):
        for o in (1, -1):
            phi = [-1] * (4 * V); inv = [-1] * (4 * V); ok = True; todo = [(0, y0)]
            while todo and ok:
                x, y = todo.pop()
                if phi[x] >= 0:
                    if phi[x] != y: ok = False
                    continue
                if inv[y] >= 0: ok = False; break
                for m in range(4):
                    xm, ym = rot(x, m), rot(y, o * m)
                    if phi[xm] >= 0 and phi[xm] != ym: ok = False; break
                    if inv[ym] >= 0 and inv[ym] != xm: ok = False; break
                    phi[xm] = ym; inv[ym] = xm
                    todo.append((D.tw[xm], A.tw[ym]))
            if ok and all(p >= 0 for p in phi):
                if all(phi[D.tw[x]] == A.tw[phi[x]] for x in range(4 * V)): return phi, o
    return None
