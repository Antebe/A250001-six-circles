"""sign_theory.py -- the two normal forms behind the sign rules R1, R2 (Lemma 8.1(b), (c)), computed with sympy.

Orientation of S^2: outer normal; 'D on the left' of a circle is taken with respect to it.  det = determinant of the
4x4 matrix with the four vectors as columns, coordinates x1..x4, <x,y> = x1y1+x2y2+x3y3-x4y4.
Every pair of crossing circles (c_i, c_j) is mapped by SO+(3,1) (which keeps det, the time direction and the
orientation of S^2) to c_i = (0,0,1,0) (disc z < 0), c_j = (s,0,t,0), s = sqrt(1-t^2) > 0 (disc s x + t z < 0):
the stabiliser SO+(2,1) of c_i is transitive on the unit spacelike vectors of c_i^perp.  Every circle with three
points in positive cyclic order is mapped to the equator with three points in that order (the stabiliser acts on the
equator as the orientation preserving Moebius group of the circle, which is transitive on such triples).
So the signs are those of the two normal forms below, for all t in (-1, 1) and all triples."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sympy as sp

def ip(x, y): return x[0]*y[0] + x[1]*y[1] + x[2]*y[2] - x[3]*y[3]
def det(*v): return sp.Matrix([list(x) for x in v]).T.det()

# R2: equator z = 0, disc z < 0.  At q=(1,0,0) the left of the tangent (0,1,0) is q x t = (0,0,1) = north, so the
# disc z<0 is on the left when phi DECREASES.  Points phi1 > phi2 > phi3 > phi1 - 2 pi are in positive cyclic order.
f1, f2, f3 = sp.symbols('f1 f2 f3', real=True)
ck = (0, 0, 1, 0)
p = lambda f: (sp.cos(f), sp.sin(f), 0, 1)
D2 = sp.simplify(sp.trigsimp(det(p(f1), p(f2), p(f3), ck)))
target = -4 * sp.sin((f1 - f2) / 2) * sp.sin((f2 - f3) / 2) * sp.sin((f3 - f1) / 2)
print('R2: det(p1,p2,p3,c_k) =', D2, '; equal to -4 sin((f1-f2)/2) sin((f2-f3)/2) sin((f3-f1)/2):',
      sp.simplify(sp.expand_trig(D2 - target)) == 0 or sp.simplify((D2 - target).rewrite(sp.exp)) == 0)
# positive order phi1 > phi2 > phi3 > phi1 - 2 pi: (f1-f2)/2, (f2-f3)/2 in (0, pi), (f3-f1)/2 in (-pi, 0): product of the
# three sines < 0, so det > 0:
print('   example f = (0, -pi/2, -pi):', det(p(0), p(-sp.pi/2), p(-sp.pi), ck), '(> 0: sign kappa = +1 for positive order)')

# R1: c_i = equator (disc z<0), c_j = (s,0,t,0).  Crossings: x = -t z/s ... on z = 0: x = 0, y = +-1.
t = sp.symbols('t', real=True)
s = sp.sqrt(1 - t**2)
ci, cj = (0, 0, 1, 0), (s, 0, t, 0)
print('   <c_i,c_i>, <c_j,c_j>, <c_i,c_j> =', ip(ci, ci), sp.simplify(ip(cj, cj)), ip(ci, cj))
pa, pb = (0, -1, 0, 1), (0, 1, 0, 1)
assert ip(pa, ci) == 0 and sp.simplify(ip(pa, cj)) == 0 and ip(pb, ci) == 0 and sp.simplify(ip(pb, cj)) == 0
# positive direction of circle i at (0,-1,0): phi decreasing, tangent -d/dphi (cos,sin,0) at phi=-pi/2 = (-1,0,0).
# moving in direction (-1,0,0) changes s x + t z by -s < 0: circle i ENTERS the disc of j at a = (0,-1,0).
D1 = sp.simplify(det(ci, cj, pa, pb))
print('R1: i enters D_j at a; det(c_i,c_j,p_a,p_b) =', D1, '(< 0 for all t in (-1,1));  <p_a,p_b> =', ip(pa, pb))
print('   so lambda_a = det/<p_a,p_b> =', sp.simplify(D1 / ip(pa, pb)), '> 0:  sign lambda_a = +tau(a)')
print('Summary for the outer-normal orientation (sigma = +1):  sign[c_i c_j p_a p_b] = -tau(a),  sign[p_a p_b p_d c_k] = +cyc.')
print('Both flip together when the orientation of the map is the other one (sigma = -1), which is the normalisation')
print('of the certificates (bfp_signs.py: s_ab = +tau, [p_a p_b p_d c_k] = -cyc).')
