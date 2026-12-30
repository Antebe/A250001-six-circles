"""The certificates in independent-check/results/angle_certificates.json, checked in exact arithmetic: for each of the 7,842 arrangements a non-negative combination of the
inequalities for the angles of triples (paper, Lemma 7.1(a), (b); written by independent-check/ineq.cpp) in which all angles cancel and the constant is <= 0.
usage: ineq codes arr_6.txt LIST > ineq.txt ; verify_angles.py ineq.txt"""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, '/tmp/six-circles/independent-check')
import lp_angle
from lp_final import rows_of, verify
C = json.load(open('/tmp/six-circles/independent-check/results/angle_certificates.json')); ok = 0
for a in lp_angle.parse(sys.argv[1]):
    c = C.get(str(a['idx']))
    if c is None: continue
    nv, rows = rows_of(a); y = [Fr(0)] * len(rows)
    for k, v in c: y[k] = Fr(v)
    ok += verify(nv, rows, y)
print('angle certificates correct:', ok, 'of', len(C)); sys.exit(ok != len(C))
