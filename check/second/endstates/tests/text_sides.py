"""text_sides.py -- the statements about sides that the text for the five states reads from the tables ("What the table shows" and so on), checked with the arrangements."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import json, arr
from arr import *
M = read_maps(); ST = json.load(open(SIX + '/check/second/endstates/data/states.json')); n = 0
def state(i): s = ST[f'five{i}']; return State(M[i], s['key'], s['Z'], s['W'])
def at(S, name, c):
    """'in' / 'out' / 'on' for the circle c at the point(s) name:  'z012' = X_012, '05' = the crossing(s) of 0 and 5"""
    if name[0] == 'z': P = [('Z', tuple(map(int, name[1:])))]
    else: x, y = map(int, name); P = [p for p in S.ends(x, y) if p[0] == 'V']
    r = {('on' if c in S.points[p]['on'] else 'in' if S.points[p]['side'][c] else 'out') for p in P}; assert len(r) == 1, (name, c, r); return r.pop()
def claim(S, name, c, what):
    global n
    if at(S, name, c) != what: raise SystemExit(f'WRONG: {name} {c} {what}')
    n += 1
def same(S, a, b, c, yes=True):
    global n
    x, y = at(S, a, c), at(S, b, c)
    if 'on' in (x, y) or (x == y) != yes: raise SystemExit(f'WRONG: {a} {b} {c}')
    n += 1
def two(S, x, y): assert all(p[0] == 'V' for p in S.ends(x, y)); global n; n += 1                    # both crossings are ordinary points
S = state(279344); inf = 'z012'
same(S, 'z024', 'z045', 1); same(S, 'z123', 'z135', 0); same(S, '05', 'z045', 1)                      # A, B, k > 0
claim(S, '01', 2, 'out'); claim(S, 'z045', 2, 'in'); claim(S, 'z135', 2, 'in')
two(S, 0, 3); same(S, '03', 'z024', 1); claim(S, '03', 4, 'in'); claim(S, inf, 4, 'out')
two(S, 1, 4); same(S, '14', 'z123', 0); claim(S, '14', 2, 'in'); claim(S, '14', 3, 'out'); claim(S, inf, 3, 'out')
claim(S, '05', 4, 'in'); same(S, '24', 'z123', 0); same(S, '35', 'z024', 1, False); assert not S.A.crosses(2, 5)
S = state(98346); inf = 'z135'
same(S, 'z012', 'z145', 3); same(S, 'z023', 'z345', 1); same(S, '01', 'z012', 3); same(S, '12', 'z012', 3); same(S, '14', 'z145', 3); same(S, '03', 'z023', 1); same(S, '23', 'z023', 1); same(S, '34', 'z345', 1)
for p in ('z012', 'z023', '34'): same(S, p, '13', 5)                                                  # a < A, b < B, k / B < B
claim(S, inf, 4, 'out'); claim(S, 'z012', 4, 'out')                                                   # (a, 0) is not between k / A and A, and a < A: so a < k / A
claim(S, inf, 2, 'in'); claim(S, '01', 2, 'out'); claim(S, '03', 2, 'in'); claim(S, '13', 2, 'in'); claim(S, inf, 0, 'in'); claim(S, '12', 0, 'in'); claim(S, '23', 0, 'in')
assert not S.A.crosses(2, 4) and S.A.crosses(0, 5)
S = state(233621)
same(S, 'z012', '25', 4, False); same(S, 'z034', '45', 2); same(S, '02', 'z012', 4); same(S, '12', '25', 4); same(S, 'z135', '25', 4, False); same(S, 'z135', '45', 2)      # A, B, k > 0, h/A > 0, N beyond (0, b)
same(S, 'z034', 'z234', 5); same(S, '12', 'z234', 5); two(S, 0, 5); same(S, '05', '25', 4, False); claim(S, 'z245', 3, 'in'); claim(S, '04', 3, 'out'); claim(S, 'z245', 1, 'out'); claim(S, '02', 1, 'in'); claim(S, '35', 1, 'out'); same(S, '15', '25', 4)
S = state(107525)
same(S, 'z034', '45', 1, False); same(S, 'z012', '15', 4, False); same(S, 'z235', '45', 1, False); same(S, 'z235', '15', 4); same(S, '04', 'z034', 1); same(S, '34', '45', 1)
two(S, 0, 5); claim(S, '05', 1, 'in'); claim(S, '45', 1, 'out'); claim(S, 'z145', 3, 'in'); claim(S, '04', 3, 'out'); claim(S, 'z145', 2, 'in'); claim(S, '01', 2, 'out'); claim(S, '04', 2, 'in'); claim(S, '25', 3, 'in'); claim(S, '03', 4, 'out')
S = state(305384); inf = 'z024'
same(S, 'z035', 'z012', 4, False); same(S, 'z234', 'z134', 0); same(S, '01', 'z012', 4); same(S, '05', 'z035', 4)                                   # A, B, g, h > 0
claim(S, '04', 2, 'in'); claim(S, 'z134', 2, 'out'); claim(S, '01', 2, 'out'); claim(S, '14', 2, 'in'); same(S, '14', 'z134', 0); claim(S, '03', 5, 'in'); claim(S, inf, 5, 'out')
two(S, 4, 5); same(S, '45', 'z134', 0, False); two(S, 2, 5); claim(S, '25', 4, 'in'); claim(S, 'z012', 4, 'out'); claim(S, 'z234', 5, 'out'); claim(S, '13', 5, 'out')
print('statements about sides:', n, 'all correct')
