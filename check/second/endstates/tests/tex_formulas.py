"""tex_formulas.py -- the displayed formulas of ENDSTATES.tex (Section on the five states) typed again and compared with the polynomials of check_five.py, which are compared there with the facts."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import check_five as C, five
from check_five import variables, put, equal, Rat
n = 0
def eq(name, x, y):
    global n
    equal(name, x, y); n += 1
# 305384: S, L, Z, r with A > 0
P = C.Case(305384); i = five.NAMES.index
def poly(N): K = P.fact(*N); j, = [j for j in K if int(P.polys[j].degrees()[i('k')])]; return P.polys[j] * K[j]
a, b, c, A, B, g, h, k = variables('a b c A B g h k'); sub = dict(a=a, b=b, c=c, A=-A, B=B, g=g, h=h, k=k); X = b*B
S = -2*a*A*(X - g)*(X - h)*c + k*(a*A + X)*(a*X + A*g) + g*(a*A**2*b + a*A**2*B + A*b*B**2 + A*b*h + a*b*B**2 - a*B*h) - a*b*(A**2*X - A**2*h - a*A*B**2 - a*A*h - B**2*h - X*h)
L = -2*a*b*A*(X - h)*(g - h)*c - a*b*k*(a*A*X + a*A*h + 2*X*h) - g*k*A*b*(2*a*A + X + h) - g*(a*A**2*X + 2*a*A**2*b**2 + a*A**2*h + 2*A*X*h + 2*A*b**2*h + a*X*h - a*h**2) + a*b*(A**2*b*X - A**2*b*h - 2*a*A*B*h - 2*a*A*b*h - b*X*h - 2*B*h**2 - b*h**2)
Z = -a*b*k*(A**2*h + a*A*X + a*A*h + X*h) - g*k*b*(a*A**2 + A*X + A*h + a*X) - g*(a*A**2*b**2 + a*A**2*h + 2*A*X*h + 2*A*b**2*h + 2*a*X*h + a*b**2*h - a*h**2) + a*b*(A**2*b*X - A**2*B*h - 2*A**2*b*h - 2*a*A*B*h - 2*a*A*b*h - b*X*h - B*h**2)
eq('S', put(poly(('second', 1, 3, 5)), sub), S); eq('L', put(poly(('causal', (0, 1, 5), (1, 3, 5))), sub), L); eq('Z', put(poly(('causal', (0, 4, 5), (1, 3, 5))), sub), Z)
U1 = (a + A)*(a + h/A); U2 = B*B + k*B + h; eq('r', put(poly(('causal', (0, 2, 4), (1, 2, 5))), sub), A*b*(U1 - U2) - A*(b - B)*(X - g))
t1 = b*(B*B - B*k + h); z1 = b*X*k - 2*X*h - 2*b**2*h + b*h*k; S0 = A**2*(b*h - g*k + b*g + B*g - b*X) + 2*A*(X - g)*(X - h) + X*(B*g + B*h + b*h - X*k) - B*g*h
Z0 = A**2*(b**2*X - X*h - b**2*g - 2*b**2*h + b*g*k + b*h*k - g*h) - b**2*X*h + b*X*g*k + b*X*h*k - 2*X*g*h - X*h**2 - b**2*g*h + g*h**2; s = a + g/a
sub1 = dict(sub, c=a*0 - 1, k=-k); eq('S at c = -1', put(poly(('second', 1, 3, 5)), sub1), a*(S0 + s*A*t1)); eq('Z', put(poly(('causal', (0, 4, 5), (1, 3, 5))), sub1), a*(Z0 + s*A*z1))
s1 = a*b*(A - B)**2 + a*B*(A**2 - h) + 2*a*A*(X - h)*(1 + c) + 2*a*A*h + A*(b*B**2 + a*A*k + X*k + b*h)
l1 = -(2*a*b**2*A*(A - B) + a*h*(A**2 - h) + 2*a*b*A*(X - h)*(1 + c) + 2*a*b*A*h + a*A**2*X + 2*a*b*A**2*k + A*b*X*k + 2*A*b**2*h + a*X*h + 2*A*X*h + A*b*h*k)
at = lambda f, x: put(f, dict(sub, g=x)); fS, fL = poly(('second', 1, 3, 5)), poly(('causal', (0, 1, 5), (1, 3, 5)))
eq('s1', at(fS, g + 1) - at(fS, g), s1); eq('l1', at(fL, g + 1) - at(fL, g), l1)
s0, l0 = at(fS, a*0), at(fL, a*0); E = (s1*l0 - l1*s0)/(a*b*(X - h)); F = a**2*l1 + l0
if E.d != 1: raise SystemExit('E is not a polynomial')
def coef(f, v, e):
    j = f.n.context().names().index(v); return Rat(f.n.context().from_dict({tuple(0 if q == j else int(x) for q, x in enumerate(m)): co for m, co in f.n.to_dict().items() if int(m[j]) == e}))
eq('E, c^2', coef(E, 'c', 2), -4*a*A**2*(X - h)**2); eq('F, c', coef(F, 'c', 1), 2*a*b*A*(X - h)*(h - a**2))
# 233621: R6, R7, R8 as in the text
a, b, d, G, A, B, k, h = variables('a b d G A B k h'); M = b**2*(1 + G) - a**2 + d**2 + d**2/G; S = a**2 + b**2 - d**2
R6 = -2*A*B*(B*b - k)*M + 2*A**2*B**2*a*b - A**2*B*a*k + 2*A*B**3*b**2*(1 + G) - A*B**2*b*k*(1 + 2*G) - A*b*k**2 + 2*B**2*a*b*k - B*a*k**2 + A*B*k*S
R7 = lambda h: A*B*(A**2 - k)*M - (A**4*B*a + A**3*B**2*b*(1 + G) + A**3*b*k*(1 + G) - A**2*B*a*k + A**2*B*k*(1 + G)*S/a) - h*(A**3*B*G - A**2*B*a + A**2*B*(1 + G)*S/a + A*B**2*b*(1 + G) - A*B*k*G + A*b*k*(1 + G) + B*a*k)
eq('R6', R6, C.r60_233621(a, b, d, G, A, B, k)); eq('R7', R7(h), C.r62_233621(a, b, d, G, A, B, k, h)); R8 = 2*(B*b - k)*R7(a*0) + (A**2 - k)*R6; lam = 2*A*b*k*(B*b - k)*(A**2 + B**2 + A*B*(a**2 + b**2 - d**2)/(a*b))
if R8.d != a.n and R8.d != 1: print('R8 denominator', R8.d)
eq('R8', coef(R8*a, 'G', 1), -lam*a)
# 98346
al, q, B, x, g, h, k = variables('al q B x g h k'); s1, s2, r1, r2 = al + h, 1 + h, q + al*k/q, B + k/B; K = k - h
Xi = 2*h*r1*r2 - (h + k)*(r1*s2 + r2*s1) + 2*k*s1*s2; Cc = -4*K**2*al - 4*h*(r1**2 + al*r2**2) + 4*(h + k)*(r1*s1 + al*r2*s2) - 4*k*(s1**2 + al*s2**2) + (r1*s2 - r2*s1)**2; Zg = q**2 + al*B**2 - (q - al)*(q - g) - al*(B - 1)*(B - g); Wg = al*(q - al)*(q - g)*(B - 1)*(B - g)
R = (q - al)*(k - q)*(q - h)*(k*al - h*q)*(B - 1)*(k - B)*(B - h)*(k - h*B); eq('Xi, C, R', q**2*B**2*(Xi**2 - K**2*Cc), 4*R)
P = C.Case(98346); a, b, cc, A, Bb, gg, hh, kk = variables('a b c A B g h k'); sub = dict(a=a, b=b, c=cc, A=A, B=Bb, g=gg, h=hh, k=kk)
def big(N): K_ = P.fact(*N); j = max(K_, key=lambda j: len(P.polys[j])); return put(P.polys[j] * K_[j], sub)
def f98(f): v = dict(zip(('al', 'q', 'B', 'x', 'g', 'h', 'k'), (a*a/b**2, a*A/b**2, Bb/b, cc*a/b, gg/b**2, hh/b**2, kk/b**2))); num = lambda p: sum((functools.reduce(lambda u, t: u * t, [v[n_]**int(e) for n_, e in zip(('al', 'q', 'B', 'x', 'g', 'h', 'k'), m)], a*0 + int(co)) for m, co in p.to_dict().items()), a*0); return num(f.n) / num(f.d)
import functools
p24, p05 = big(('pair', 2, 4)), big(('pair', 0, 5)); y = f98(-(4*K**2*x**2 + 4*Xi*x + Cc)) / p24; w = f98((2*q*B*x - Zg)**2 - 4*Wg) / p05
for nm, t in (('p24', y), ('p05', w)):
    if C.core_square_ok(t) != 1: raise SystemExit(f'{nm} {t.n} {t.d}'[:600])
    n += 1
# 107525, step 4a:  the parameters of the two certificates
Y, p, r, ro, K, om = variables('Y p r ro K om'); mu = Y + p + r; B = mu**2/Y - Y; L = (Y + p)**2/Y - Y; A = B*L/K
eq('mu', Y*(Y + B), mu**2); eq('n', Y*(Y + L), (Y + p)**2); eq('root', (Y + B)*(Y + L), (mu*(Y + p)/Y)**2)
X = mu + ro; tc = (X**2 + mu**2 - K*X)/(X*Y); eq('m(N) = 0', X**2 + Y**2 - tc*X*Y - K*X + B*Y, K*0)
# the hand proof for [279344_a]
B, k, v, A, a, ka = variables('B k v A a ka'); b = v**2/B; T = (A**2 + k)/A; U1 = (a - A)*(a - k/A); U2 = (b - B)*(b - k/B); m = (a**2 + b**2 - U1 - U2)/(2*a*b); c2 = ((B - b)*B*(A**2 + k) + 2*A*v*(k - B**2))/(2*A*B*(k - b*B))
eq('1 - c2', 1 - c2, (B - v)*(2*A*(k + v*B) - (B + v)*(A**2 + k))/(2*A*B*(k - v**2))); eq('c2', c2, ((B**2 - v**2)*T + 2*v*(k - B**2))/(2*B*(k - v**2))); eq('m', m, B/(2*v**2)*(T - (2*k - v**2 - k*v**2/B**2)/a))
k = ka**2; m1 = B/(2*v**2)*(2*(k + v*B)/(B + v) - (2*k - v**2 - k*v**2/B**2)/v); c21 = (B**2 + v*ka)/(B*(ka + v)); eq("c2'", ((B**2 - v**2)*2*ka + 2*v*(k - B**2))/(2*B*(k - v**2)), c21)
eq("c2' - m'", c21 - m1, (B - v)*(ka - v)*(2*B**2*ka**2 + 4*B**2*ka*v + B**2*v**2 + 2*B*ka**2*v + 4*B*ka*v**2 + ka**2*v**2 + 2*ka*v**3)/(2*B*v**3*(B + v)*(ka + v)))
# the hand proof of (*), state 107525;  Y = 1, B = mu^2 - 1, L = n^2 - 1
mu, nn, A, c, lam, y = variables('mu n A c lam y'); kap = (mu**2 - 1)*(nn**2 - 1); K = kap/A; B = mu**2 - 1; L = nn**2 - 1; X = mu
E = (A - K)*(X**2 + 1 - 2*c*X - A*X) + A*(B + L - 2*c*K); eq('E', E, (A - K)*(mu**2 + 1 - 2*c*mu - A*mu) + A*(mu**2 + nn**2 - 2) - 2*c*kap)
Ea = lambda A_, c_: put_(E, dict(mu=mu, n=nn, A=A_, c=c_, lam=lam, y=y))
def put_(f, sub):
    names = f.n.context().names(); g = lambda p: sum((functools.reduce(lambda u, t: u*t, [sub[x]**int(e) for x, e in zip(names, m_) if e], mu*0 + int(co)) for m_, co in p.to_dict().items()), mu*0); return g(f.n)/g(f.d)
Th = lambda y: (mu**2 - 1)*(nn**2 - 1)*y**3 - (2*nn - 1)*(nn + 1)*(mu**2 - 1)*y**2 + (mu**2*(nn**2 + 2*nn - 2) - nn**2)*y - mu**2*(nn - 1)
eq('Theta', Ea(A, mu*nn - (A + K)/2), (mu**2 - 1)**2*(nn - 1)*(nn + 1)**2/(mu*A**2)*Th(mu*A/((mu**2 - 1)*(nn + 1))))
gA = Ea(A, mu*0 - 1); eq('g', gA, A*(mu + 1)**2 - mu*A**2 - kap*(mu + 1)**2/A + kap*mu + A*(mu**2 + nn**2 - 2) + 2*kap)             # its derivative is the one in the text
eq('g(A0)', Ea((mu + 1)*(nn + 1), mu*0 - 1), -(mu + 1)*(nn - 1)*(mu**2 - nn**2)); eq('sum', (mu - 1)*(nn + 1) + (mu + 1)*(nn - 1), 2*(mu*nn - 1)); eq('product', (mu - 1)*(nn + 1)*(mu + 1)*(nn - 1), kap)
eq('sum 0', (mu + 1)*(nn + 1) + (mu - 1)*(nn - 1), 2*(mu*nn + 1)); Tp, Tm = [3*mu**4 + (nn**2 - 4*nn + 1)*mu**2 + s_*4*(nn - 1)*mu - nn**2 for s_ in (1, -1)]
q = Th((mu/(mu + 1) + lam*mu/(mu - 1))/(1 + lam)) / -((mu + 1)**3*(mu**2 - nn**2)*lam**3 + (mu + 1)*Tp*lam**2 + (mu - 1)*Tm*lam + (mu - 1)**3*(mu**2 - nn**2)); eq('Theta in lambda', q, mu/((mu**2 - 1)**2*(1 + lam)**3))
eq('T-', Tm - (3*mu**4 - 3*mu**2*nn**2), (2*nn - 1)**2*mu**2 - 4*(nn - 1)*mu - nn**2); eq('T- at mu = n', (2*nn - 1)**2*nn**2 - 4*(nn - 1)*nn - nn**2, 4*nn*(nn - 1)*(nn**2 - 1))
# the hand proof for state 305384, k < 0 (k replaced by -k)
A, B, b, g, H, k, om = variables('A B b g H k om'); h = H**2; X = b*B; D = X - h; u = b**2 - k*b + h
t1 = b*(B*B - B*k + h); z1 = b*k*(X + h) - 2*h*(X + b**2); eq('z1', z1, b*X*k - 2*X*h - 2*b**2*h + b*h*k); S0 = A**2*(b*h - g*k + b*g + B*g - b*X) + 2*A*(X - g)*(X - h) + X*(B*g + B*h + b*h - X*k) - B*g*h
Z0 = A**2*(b**2*X - X*h - b**2*g - 2*b**2*h + b*g*k + b*h*k - g*h) - b**2*X*h + b*X*g*k + b*X*h*k - 2*X*g*h - X*h**2 - b**2*g*h + g*h**2
P_ = h*(B + b) - X*k + A*(X - h); R_ = A*(B + b - k) - (X - h); eq('t1 Z0 - z1 S0', t1*Z0 - z1*S0, b*(X - g)*(P_**2 - h*R_**2)); eq('z1 bound', b*(B + h/B)*(X + h) - 2*h*(X + b**2), (X - h)*(X**2 - h*b**2)/X)
G = lambda w: A**2*(h*(1 + w)**2 - b**2) + 2*A*b*(b**2 - h - (X + h)*w) + h*b**2 - (X*w - b**2)**2; eq('G', b**2*(h*R_**2 - P_**2), D**2*G(u/D)); eq('t', B*B - k*B + h, ((X - b**2)*D + X*u)/b**2)
w0 = (b**2 - X)/X; eq('G(w0)', G(w0), b**2*(A - B)**2*(h - B**2)/B**2); dG = 2*A**2*h*(1 + om) - 2*A*b*(X + h) - 2*X*(X*om - b**2); eq("G'", (G(om + 1) - G(om - 1))/2, dG); eq("G'(w0)", 2*A**2*h*(1 + w0) - 2*A*b*(X + h) - 2*X*(X*w0 - b**2), 2*b*(A - B)*(A*h - b*B**2)/B)
f = lambda e, k: h*(B + b) - X*k + A*(X - h) + e*H*(A*(B + b - k) - (X - h)); eq('k = 2H, -', f(-1, 2*H), -(A - H)*(H - B)*(b - H)); eq('k = 2H, +', f(1, 2*H), (A + H)*(B + H)*(b + H) - 4*H*(X + A*H))
z = b; eq('zeta', (A + H)*(z + H)**2 - 4*H*(z**2 + A*H), (z - H)*(A*(z + 3*H) - H*(3*z + H)))
print('formulas checked:', n)
