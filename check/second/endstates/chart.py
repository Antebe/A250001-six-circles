"""chart.py -- the parametrizations ("charts") of the touchpt end states, rebuilt from the list of steps in the certificate; my own code.

Coordinates: four of the points of the position are the basis V_0..V_3 (future null vectors), Q(V_i, V_j) = -q_ij, q_ij > 0.  A form is the row of its values at V_0..V_3.
Steps (see ENDSTATES.tex, Section 2):
  circle c, conditions R, free places F:  R spans the known part of the plane c (points of c, tangents at points of contact);  c = sum of x_f B_f, where B_f is the form that is 0 on R and on V_g, g in F - f
  point z on c (y a known point of c; a, b vectors of the plane c):  X_z ~ Q(d, d) y - 2 Q(y, d) d, d = u a + v b
  second z on the line of c, d (y the known end):  X_z ~ Q(Y, Y) y - 2 Q(y, Y) Y
  triple z: X_z = X(H_a, H_b, H_c), equation Q(X_z, X_z) = 0
For every step `why` records why the vectors are not 0 at EVERY realization of the state (independence of four points, distinct points of the sphere).  Where this is not true for
every realization, `perturb` records why it is true for some realization next to any given one:  the four points of the basis (all points Z, W can be chosen freely on the sphere), or a
point that moves freely on its circle."""
import itertools, functools
from flint import fmpz_mpoly_ctx, Ordering
from arr import C6, Bad

QIJ = list(itertools.combinations(range(4), 2)); NAMES = [f'q{i}{j}' for i, j in QIJ] + [f'x{i}' for i in range(14)]
CTX = fmpz_mpoly_ctx.get(NAMES, Ordering.degrevlex); GEN = dict(zip(NAMES, CTX.gens())); ONE, ZERO = CTX.constant(1), CTX.constant(0)
E = [[ONE if i == j else ZERO for j in range(4)] for i in range(4)]


def q(i, j): return GEN[f'q{min(i, j)}{max(i, j)}']
def add(L): return functools.reduce(lambda x, y: x + y, L, ZERO)
def dot(x, y): return add([a * b for a, b in zip(x, y)])
def Q(x, y): return -add([q(i, j) * (x[i] * y[j] + x[j] * y[i]) for i, j in QIJ])
def d3(a, b, c): return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])
def X(f, g, h):
    """e(X) = det[e, f, g, h]"""
    R = (f, g, h); return [(-1) ** j * d3(*[[r[i] for i in range(4) if i != j] for r in R]) for j in range(4)]
def lin(*L): return [add([s * v[i] for s, v in L]) for i in range(4)]
G = [[-q(i, j) if i != j else ZERO for j in range(4)] for i in range(4)]
ADJ = [[(-1) ** (i + j) * d3(*[[G[r][s] for s in range(4) if s != j] for r in range(4) if r != i]) for j in range(4)] for i in range(4)]
DET = dot(G[0], ADJ[0])                                                                              # det Q < 0:  Q* has the matrix -ADJ (= |det| * inverse)
def QS(f, g): return -add([f[i] * g[j] * ADJ[i][j] for i in range(4) for j in range(4)])


def primitive(*V):
    """the vectors without their common factor"""
    g = ZERO
    for v in V:
        for x in v: g = g.gcd(x)
    if g == 0: raise Bad('a vector is always 0')
    return [[exact(x, g) for x in v] for v in V]


def exact(x, g):
    a, r = divmod(x, g)
    if r != 0: raise Bad('division')
    return a


class Chart:
    def __init__(s, S, cert):
        s.S = S; tup = lambda z: tuple(int(c) for c in z); s.name = {z: ('Z', z) for z in S.z} | {w: ('W', w) for w in S.w}
        s.base = [s.name[tup(z)] for z in cert['base']]; s.P = {p: E[i] for i, p in enumerate(s.base)}; s.H = {}; s.n = 0; s.gauge = []; s.E = None; s.why = []; s.par = {}
        if len(set(s.base)) != 4: raise Bad('basis')
        s.perturb = []; s.free_on = {}
        why = s.independent(s.base, base=False)
        if not why: s.perturb.append(('basis', s.free_points())); why = 'after a small change'
        s.need('basis', why)
        for t in cert['steps']:
            if t[0] == 'circle': s.circle(t[1], t[2], t[3])
            elif t[0] == 'point': s.point(tup(t[1]), t[2], tup(t[3]), t[4], t[5])
            elif t[0] == 'second': s.second(tup(t[1]), t[2], t[3], tup(t[4]), t[5])
            elif t[0] == 'triple': s.triple(tup(t[1]))
            else: raise Bad(f'step {t[0]}')
        if set(s.H) != set(C6) or set(s.P) != set(s.name.values()): raise Bad('the chart is not complete')
        if (s.E is None) != ('solve' not in cert): raise Bad('equation')
        s.check()

    # ---- why the vectors are independent at every realization
    def on(s, p, c): return c in s.S.points[p]['on']
    def independent(s, P, base=True):
        """four different points of the sphere that are independent: the basis, or three of them are on one circle and the fourth is not (three points of a sphere are never on a line)"""
        if len(set(P)) != 4: return None
        if base and set(P) == set(s.base): return 'basis'
        for c in C6:
            n = [p for p in P if s.on(p, c)]
            if len(n) == 3: return f'three on circle {c}'
        return None
    def free_points(s):
        """an order of the circles such that every circle has at most three conditions (its points of Z and W, and a tangent for each contact with a circle before it): then all the
        points can be moved independently on the sphere, and the circles follow"""
        cnt = {c: sum(c in p['on'] for n, p in s.S.points.items() if n[0] in 'ZW') for c in C6}
        for order in itertools.permutations(C6):
            if all(cnt[c] + sum(c in w and order.index((set(w) - {c}).pop()) < i for w in s.S.w) <= 3 for i, c in enumerate(order)): return f'free points, circles in the order {order}'
        raise Bad('no order with free points')
    def movable(s, P):
        """three of the four points are in the basis, the fourth p was constructed as a point of a circle c: it can be moved along c, and is not always in the plane of the three others,
        because one of these is not on c"""
        new = [p for p in P if p not in s.base]
        if len(new) == 1 and new[0] in s.free_on and s.E is None and any(not s.on(p, s.free_on[new[0]]) for p in P if p != new[0]):
            s.perturb.append((new[0], f'moves on circle {s.free_on[new[0]]}')); return 'after a small change'
        return None
    def need(s, what, why):
        if not why: raise Bad(f'not proved: {what}')
        s.why.append((what, why))

    def new(s, kind): x = f'x{s.n}'; s.n += 1; s.par[x] = kind; return GEN[x]

    def tangent(s, w, d, i):
        """a second vector of the tangent of d at T_w, in the coordinate plane v_i = 0;  it is not 0 and independent of T_w because the i-th coordinate of T_w is not 0"""
        T = s.P[s.name[w]]; p = s.name[w]
        why = 'basis vector' if p == s.base[i] else s.independent([p] + [b for j, b in enumerate(s.base) if j != i])
        if why: s.need(f'coordinate {i} of {p}', why)
        else: s.other.append((w, d))                                                                 # then the result must not depend on i (see `circle`)
        return s.tangent_vector(w, d, i)

    def tangent_vector(s, w, d, i):
        T = s.P[s.name[w]]; v, = primitive(X(s.H[d], [Q(T, e) for e in E], E[i])); return v

    def circle(s, c, cond, F):
        if c in s.H: raise Bad('circle twice')
        R = []; pts = []; tans = []; s.other = []
        for t in cond:
            if t[0] == 't':
                w = tuple(t[1]); d, = set(w) - {c}
                if w not in s.S.w or c not in w or s.name[w] not in pts or d not in s.H: raise Bad('tangent')
                R.append(s.tangent(w, d, t[2])); tans.append(s.name[w])
            else:
                p = s.name[tuple(t)]
                if not s.on(p, c) or p not in s.P or p in pts: raise Bad('condition')
                R.append(s.P[p]); pts.append(p)
        if len(R) == 4:
            i = F; keep = [r for j, r in enumerate(R) if j != i]; kp = [t for j, t in enumerate(cond) if j != i]
            # three conditions: three different points of c, or two and the tangent at one of them
            if len(tans) != 1 or not (all(t[0] != 't' for t in kp) or s.name[tuple([t for t in kp if t[0] == 't'][0][1])] in [s.name[tuple(t)] for t in kp if t[0] != 't']): raise Bad('four conditions')
            s.H[c], = primitive(X(*keep)); s.need(f'circle {c}', 'three independent conditions')
            if s.other:                                                                              # the primitive vector is the same for all four coordinate planes; one of them is good
                j, = [j for j, t in enumerate(kp) if t[0] == 't']; w, d = s.other[0]
                for l in range(4):
                    k2 = list(keep); k2[j] = s.tangent_vector(w, d, l); h, = primitive(X(*k2))
                    if h != s.H[c] and h != [-x for x in s.H[c]]: raise Bad('the tangent depends on the coordinate plane')
                s.need(f'coordinate of {s.name[w]}', 'the same circle for all four coordinate planes')
            s.equation(dot(s.H[c], R[i])); return
        if s.other: raise Bad('tangent')
        r = len(R)
        if r > 3 or len(tans) > 1: raise Bad('conditions')
        if r == 3: s.need(f'circle {c}', 'three different points' if not tans else 'two points and the tangent at one of them'); s.H[c], = primitive(X(*R)); return
        F = list(F)
        if len(set(F)) != 4 - r or F != sorted(F) or any(f not in range(4) for f in F): raise Bad('free places')
        VF = [s.base[f] for f in F]
        if tans:                                                                                    # the tangent L_w and two points of the basis: one of them on a circle of w, the other one not
            w = tans[0][1]; why = next((f'tangent and one point in plane {e}' for e in w if sum(s.on(p, e) for p in VF) == 1), None)
        else: why = s.independent(pts + VF) or s.movable(pts + VF)
        s.need(f'circle {c}: {pts} + {VF}', why)
        if any(s.on(p, c) for p in VF): raise Bad('a free place on the circle: a parameter would be 0')
        B = [X(*(R + [E[g] for g in F if g != f])) for f in F]; B = primitive(*B)
        for f, b in zip(F, B):
            if b[f] == 0 or any(b[g] != 0 for g in F if g != f) or any(dot(b, y) != 0 for y in R): raise Bad('B')
        x = [s.new(('value', c, f)) for f in F]; s.gauge.append(str(x[0])); s.H[c] = lin(*zip(x, B))

    def point(s, z, c, y, a, b):
        p, y = s.name[z], s.name[y]
        if p in s.P or c not in s.H or not s.on(p, c) or not s.on(y, c) or y not in s.P: raise Bad('point')
        vec = []; kinds = []
        for t in (a, b):
            if t[0] == 'v': _, i, j = t; vec.append(lin((s.H[c][j], E[i]), (-s.H[c][i], E[j]))); kinds.append(('v', i, j))
            else:
                r = s.name[tuple(t)]
                if not s.on(r, c) or r not in s.P or r == y: raise Bad('point')
                vec.append(s.P[r]); kinds.append(('p', r))
        P = [k[1] for k in kinds if k[0] == 'p']; V = [k[1:] for k in kinds if k[0] == 'v']
        if len(P) == 2: why = P[0] != P[1] and 'three different points'
        elif len(P) == 1: why = s.independent([y, P[0], s.base[V[0][0]], s.base[V[0][1]]])           # b = plane c and the line V_i V_j;  on the line y P only if the four points are in one plane
        else:                                                                                       # a = c_j V_i - c_i V_j, b = c_k V_i - c_i V_k:  independent if c_i != 0, and y = the fourth vector of the basis
            i = V[0][0]; why = V[1][0] == i and V[0][1] != V[1][1] and not s.on(s.base[i], c) and {i, V[0][1], V[1][1]} | {s.base.index(y) if y in s.base else -1} == set(range(4)) and 'basis'
        s.need(f'point {z} on {c}: {y}, {kinds}', why); u, v = s.new(('u', z)), s.new(('v', z)); s.gauge.append(str(u)); d = lin((u, vec[0]), (v, vec[1])); Y = s.P[y]
        s.P[p], = primitive(lin((Q(d, d), Y), (-2 * Q(Y, d), d))); s.free_on[p] = c; s.known(p, {c})

    def second(s, z, c, d, y, i):
        p, y = s.name[z], s.name[y]
        if p in s.P or c == d or not {c, d} <= set(z) or not (s.on(y, c) and s.on(y, d)) or y not in s.P or not {c, d} <= set(s.H): raise Bad('second')
        s.need(f'second point {z}: coordinate {i} of {y}', 'basis vector' if y == s.base[i] else s.independent([y] + [b for j, b in enumerate(s.base) if j != i]))
        Y = X(s.H[c], s.H[d], E[i]); s.P[p], = primitive(lin((Q(Y, Y), s.P[y]), (-2 * Q(s.P[y], Y), Y))); s.known(p, {c, d})

    def known(s, p, used):
        for e in s.S.points[p]['on']:
            if e not in used and e in s.H: s.free_on.pop(p, None); s.equation(dot(s.H[e], s.P[p]))

    def triple(s, z):
        p = s.name[z]
        if p in s.P or not set(z) <= set(s.H): raise Bad('triple')
        s.need(f'triple {z}', 'no minor is 0'); s.P[p], = primitive(X(*[s.H[c] for c in z])); s.equation(Q(s.P[p], s.P[p]))

    def equation(s, e):
        if s.E is not None or e == 0: raise Bad('equation')
        s.E = e

    def check(s):
        """all incidences: identities, or multiples of the equation E (checked again modulo the factor f in cases.py)"""
        s.open = []
        for p, v in s.P.items():
            for t in [Q(v, v)] + [dot(s.H[c], v) for c in s.S.points[p]['on']]:
                if t != 0: s.open.append(t)
        for w in s.S.w:                                                                              # the planes of w have the same tangent at T_w
            T = s.P[s.name[w]]; t = [Q(T, e) for e in E]; M = [t, s.H[w[0]], s.H[w[1]]]
            for j in range(4):
                m = d3(*[[r[i] for i in range(4) if i != j] for r in M])
                if m != 0: s.open.append(m)
        if s.E is None and s.open: raise Bad('an incidence does not hold')
