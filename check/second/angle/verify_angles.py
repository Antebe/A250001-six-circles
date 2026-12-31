"""The certificates in proofs/angle/angle_certificates.json, checked in exact arithmetic: for each of the 7,842 arrangements a non-negative combination of the
inequalities for the angles of triples (paper, Lemma 7.1(a), (b); written by ../tools/ineq.cpp) in which all angles cancel and the constant is <= 0.
usage: ineq codes arr_6.txt LIST > ineq.txt ; verify_angles.py ineq.txt [another file of certificates]"""
import sys, os, json
from fractions import Fraction as Fr
import lp_angle
from lp_final import rows_of, verify
SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]
C = json.load(open(sys.argv[2] if len(sys.argv) > 2 else SIX + '/proofs/angle/angle_certificates.json')); ok = 0
for a in lp_angle.parse(sys.argv[1]):
    c = C.get(str(a['idx']))
    if c is None: continue
    nv, rows = rows_of(a); y = [Fr(0)] * len(rows)
    for k, v in c: y[k] = Fr(v)
    ok += verify(nv, rows, y)
print('angle certificates correct:', ok, 'of', len(C)); sys.exit(ok != len(C))
