"""test_hand.py -- the inequalities that are proved by hand in Section "five states" at random exact rational points of their regions.   usage: test_hand.py SEED COUNT"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, random, math
from fractions import Fraction as Fr
rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
def pos(s=1.5): return Fr(math.exp(rnd.gauss(0, s))).limit_denominator(10 ** 4) + Fr(1, 10 ** 4)
bad = 0; n = 0
while n < N:                                                                                         # c2 < 1 implies m < c2  (state 279344)
    v = pos(); B = v + pos(); ka = B + pos(); k = ka * ka; a = v / (1 + pos()); lo, hi = Fr(0), Fr(0); A = ka * (1 + pos(1)) ** rnd.choice((1, -1))
    b = v * v / B; T = (A * A + k) / A; m = (a * a + b * b - (a - A) * (a - k / A) - (b - B) * (b - k / B)) / (2 * a * b); c2 = ((B - b) * B * (A * A + k) + 2 * A * v * (k - B * B)) / (2 * A * B * (k - b * B))
    if c2 >= 1: continue
    n += 1; bad += not m < c2
print('279344: c2 < 1 =>  m < c2', n, 'points, false', bad); bad = n = 0
while n < N:                                                                                         # (*), state 107525
    nn = 1 + pos(); mu = nn + pos(); kap = (mu ** 2 - 1) * (nn ** 2 - 1); K = Fr(math.sqrt(kap)).limit_denominator(10 ** 6) / (1 + pos()); A = kap / K; c = 1 - 2 / (1 + pos(2))
    if A < K or A + K + 2 * c < 2 * mu * nn: continue
    n += 1; X = mu; E = (A - K) * (X * X + 1 - 2 * c * X - A * X) + A * (mu ** 2 + nn ** 2 - 2 - 2 * c * K); bad += not E < 0
print('107525: (*)', n, 'points, false', bad); bad = n = 0
while n < N:                                                                                         # P^2 < h R^2, state 305384, k < 0
    y1 = pos(); y2 = y1 + pos(); h = y1 * y2; k = y1 + y2; B = y1 / (1 + pos()); b = y2 + pos(); X = b * B; A = Fr(math.sqrt(X)).limit_denominator(10 ** 6) + pos()
    if X <= h or A * A <= X: continue
    n += 1; P = h * (B + b) - X * k + A * (X - h); R = A * (B + b - k) - (X - h); z1 = b * k * (X + h) - 2 * h * (X + b * b); bad += not (P * P < h * R * R and z1 < 0)
print('305384: P^2 < h R^2, z1 < 0', n, 'points, false', bad)
