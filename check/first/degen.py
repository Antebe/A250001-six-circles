"""degen.py: nodes of proofs/keyflow that are dead because a tree of motions ends in positions with triple points AND touching circles that do not exist ("why": "degen").
An extension of limit.py (five triple points at the end, no circles that touch) with another, simpler proof that the events come one by one.

Setting (see keyverify.py).  Q = the form of the sphere, h_c = the forms of the six planes, L_cd = the line of the planes c and d, X_z = the point of the three planes z.  A position is p = (h, Q).
A state is (A, k, Z, W): a labelled arrangement A, a key k, a set Z of triangular faces and a set W of faces with two edges, given by their circles and their sides.  We write z, w also for the circles.
p realizes the state if the circles of p have the cells of A where the faces Z are shrunk to points and the two circles of every w only touch (A shows the digons w: there they cross), the key is k (so no four planes have a common point), Q(X_z, X_z) = 0 for z in Z,
   the two circles of w touch at a point T_w, no other three circles have a common point and no other two circles touch.  So the points X_z, T_w are different, no z contains a w, and the faces Z, W have no common vertices in A.  Mirror images and renumberings do not matter.
1. The sets M.  C(Z, W) = the closed set of all p with Q(X_z, X_z) = 0 for z in Z and disc(Q on L_w) = 0 for w in W:  n = |Z| + |W| equations with integer coefficients.  All sets here are defined over the rational numbers, `irreducible` is meant over them too.
   Every state of a tree comes with an irreducible closed subset M of C(Z, W) of the codimension n.  p in M is generic if it is in no closed subset of M that is smaller.  There are only countably many of these sets, so near a real point of M where M is smooth there are generic real points.
   (A, k, Z, W, M) is dead if no generic p of M realizes the state.   For the root Z = W = {}, M = everything: this is dead exactly if the node (A, k) is, because the drawings of a node are an open set.
2. Samples.  A sample of M is a position modulo the prime Pr that comes from a point of M over the Pr-adic integers.  If a polynomial with integer coefficients is not 0 modulo Pr at ONE sample, then it is not 0 on M, so it is not 0 at a generic p.  Everything below is tested in this way.
   Every state of a tree has a list of samples, one or more:  M contains at least one of them, but we do not know which one, so every test is done for all of them.   The root: random numbers.   `free`: the n linear forms R -> R(X_z, X_z), R(T_w, T_w) are independent at a sample.  They are the derivatives of the n equations in the direction (0, R) (up to factors that are not 0), so:
     (a) C(Z, W) is smooth there and has the codimension n: M is the only component of it through this point, so M is a component of C(Z, W);
     (b) if we change the sample in an irreducible family of positions of C(Z, W), it stays on M.  `spread`: a plane c is replaced by another one with the same points X_z and lines L_w;  Q by another form with these points and these tangents at T_w;
     (c) at a generic p the numbers R(X_z, X_z), R(T_w, T_w) can have all signs for a small change Q + r R:  this gives drawings with the arrangement A in which some of the triangles are turned over and some of the digons w have disappeared, in all combinations: the resolutions.
3. Pencils that keep the state.  dir 0, 1 (Q + t h_a h_b, Q - t h_a h_b): a or b is in every z and every w (then h_a h_b = 0 at X_z and on L_w).  dir 2, 3 (b moves to a, h_b + t h_a or h_b - t h_a): every z with b contains a, and the only w with b is {a, b}
   (X_z and L_w do not move).  So C(Z, W) is kept.  The motion is an action of the additive group, which is connected, so it also keeps every component of C(Z, W): M by (a).
4. The events.  `Way`: the polynomials f_x(t) whose zeros are the times of the events x:  Q(X_R, X_R) for a triple R not in Z ('flip');  disc(Q on L_cd) for c, d not in W and in no z ('pair');  Q(X_z, Y) on L_cd for c, d in one z ('touch': the double zero is X_z then);
     det Q ('sphere'), det Q on the plane c ('plane': the plane touches the sphere);  dir 2, 3: a minor ('minor'), h_b(T_w) ('meet').   No event: c, d in two z (Q on L_cd is a multiple of one form), R that contains two circles of two z;  dir 0, 1: R that contains a w.
     Factors:  dir 2, 3: X_R comes to X_z if b in R and the others of R are in z: f_R has the factor minor(z + b).  R that contains a w, b in R: f_R = const h_b(T_w)^2, the event 'meet'.
     The coefficients are polynomials on M, the degree is at most the number n that `f` gives.  Two circles that both touch a and b: see 6.
   `single`: at a sample every two of these polynomials have no common zero (with n and m as formal degrees the resultant is not 0) and no double zero.  So this is true for a generic p, for all directions of the pencil: the events come one by one, and each of them is a simple zero.
     Two planes that touch the sphere at the same time do not matter:  a circle that crosses another one cannot shrink to a point without a triple point or two circles that touch, and these come at another time.  Every circle crosses another one (tested).
   Let p* be the position at the first event x, p generic in M.  Let M* = the closure of the set of all positions with f_x(t) = 0 on the ways of the points of M.
     M* has one or two components, given by the factors of f_x over the functions on M.  There is only one if the degree of f_x is 1, or if f_x has no zero modulo Pr at one sample where M is smooth (a discriminant that is the square of a function on M is a square at this point too).
     So `follow` takes one zero as a sample, or both of them:  one sample for every component.   Now let M* be the component with p*.
     Its points and the motion backwards give p:  dim M <= dim M* + 1, and M* is a smaller closed subset of M, so its codimension is n + 1.  If p* were in a smaller closed subset of M*, then p would be in a set of a dimension < dim M.  So p* is generic in M*.
     Samples of M*: f_x has a simple zero modulo Pr at the sample, so it has a zero over the Pr-adic integers (Hensel).
   x = a minor: the positions after p* are generic in M, only the key is another one.
5. The lists.  p generic realizes the state, x the first event.  All resolutions p + r R (r small) have the same planes and move along the same pencil, and by 4. (simple zeros at different times) their first event is x too, with the same circles and sides.
   So x is in the list of the events of EVERY resolution (V.events).   x is impossible if some resolution does not have it, or if for some resolution all events with this name lead to dead nodes, or if its face has a common vertex with one of Z, W.
   If x = R, a triangle:  p* realizes (A, k, Z + R, W).  x = c, d touch: p* realizes (A', k, Z, W + {c, d}), A' = the one of the two arrangements before and after x in which c and d cross.   A minor: (A, k', Z, W).
   A minor S = 0 where S contains a z (four circles through X_z), h_b(T_w) = 0 (b passes the point of contact) and two circles c, d of a z that touch at X_z are not followed:  if a list of events of a resolution has one, the pencil is refused.
     (c, d touch at X_z: in the resolutions with X_z outside of the ball {c, d} is a digon that disappears, the kind "collapse".   b comes to T_w: in the resolutions with the digon w, b first passes a vertex of this small digon, a triangle with w and b.)
   Two faces of A with the same circles and the same sides are refused.
6. Ends without an event (keyverify.py), with the cells of p instead of the faces of a drawing: the faces of A without Z and W, without the edges that belong to Z and W;  the two edges of c beside the edge of d at a digon w = {c, d} are one arc of c at p.
     Q_t becomes singular with the vertex K:  if h_c(K) = 0 then det(Q_t on the plane c) = 0 too, which is not possible at the same time (`single`), up to the flat circles below.  So there are two cells with opposite sides for all circles, and the ball grows there.
     Flat circles (dir 0, 1, a != b):  c touches a at T and b at T'.  Q_t on the plane c = s(t) h_a h_b + m l^2 with l = 0 the line T T', s linear, m a number not 0.   At s = 0 the plane c touches the cone Q_t along this line, K is on it, and s is a factor of det Q_t and of the discriminants on L_cd.
       The factors s are taken out of the polynomials, and `single` tests them like an event:  at s = 0 nothing else happens.   When s comes to 0 the circle c is the double segment T T':  the part of the sphere on one side of c, the thin one, shrinks to this segment.
       K is not on the segment:  the ball does not shrink to K because T and T' stay, so Q_t(K, K) > 0 before s = 0, and Q_t < 0 inside of c.
       So: the ball shrinks at the points of the disk of c;  no crossing, no X_z and no T_w that is not on c lies on the thin side (it would be on the plane c at s = 0);  the arcs of the other circles on the thin side go from one long edge of the segment to the other one,
       so the order on c is a, a, d1 .. dm, b, b, dm .. d1;  and there are two cells near K and -K where the ball grows: on the other side of c, and with opposite sides for all other circles.
       On the way T, T', K along the line every other plane has at most one zero:  a at T, b at T', d1 .. dm between them.  This gives the sides of K for these circles.   A circle that touches c, not a and not b, is refused.
     Q + t h_a^2, t -> infinity:  refused if Z or W is not empty.
     Q + t h_a h_b, t -> infinity: a and b do not cross (they can touch: det Q_t is linear in t then) and the ball grows between them;  every other line L_cd gets two zeros, so all other circles cross pairwise (touching is not enough).
       If a and b cross or the ball does not grow between them, Q_t becomes singular.
     b arrives at a (dir 2, 3):  a late position has a thin strip between a and b.  Its cells have one edge of b, and one of a or none (between two circles that meet at an X_z on a;  inside a circle that touches a).
7. Fewer conditions (`drop`).  If a generic p of M realizes (A, k, Z, W), then for z in Z and both signs there are positions near p that realize (A', k, Z - z, W), A' = A or A with z turned over, and they are on the component of C(Z - z, W) through p.  In the same way for w (A' with or without the digon).
   Which component?  M0 = all (h, T, Q) with a point T_w of L_w for every w and with the |Z| + 2 |W| linear conditions Q(X_z, X_z) = 0, Q(T_w, Y) = 0 for Y on L_w, over the open set of all (h, T) where these are independent: a vector bundle, so it is irreducible.
   If they are independent at a sample (the second result of `free`), M is the closure of the image of M0, and the same is true without z or w.  So the new state has the set M0 without this condition: the sample is a new random position (`fresh`).
8. The last states are excluded by certificates of their own (touchpt.py).  Such a certificate shows that no generic p of M realizes the state, if certain polynomials are not 0 modulo Pr at the samples of M:  `check` calls this test for all samples, with the circles in the numbering of the certificate.

Tree: {"lemma": id} | {"pencil": [a, b, dir], "next": [[kind, circles, sides, tree], ..]} (the events that are possible) | {"drop": circles, "turn": 0 or 1, "then": tree} (turn 1: A' is A with this face turned over / removed)"""
import itertools, random
from flint import nmod_mat, nmod_poly
import keyverify as V
from limit import TRI, PAIRS, MON, Bad, value, rows, name

# ---------------------------------------------------------------- positions modulo a prime

Pr = 2 ** 60 - 1815; MATS = {}                                                                 # -1, 2, 3, 5 are squares modulo Pr


def poly(f, n):
    """the polynomial of degree <= n <= 4 with the values f(0), .., f(n)"""
    if n not in MATS: MATS[n] = nmod_mat([[pow(s, j, Pr) for j in range(n + 1)] for s in range(n + 1)], Pr).inv()
    return nmod_poly([int(v) for v in (MATS[n] * nmod_mat([[f(s) % Pr] for s in range(n + 1)], Pr)).entries()], Pr)


def det(M): return int(nmod_mat([[v % Pr for v in r] for r in M], Pr).det())


def cross(f, g, h):
    """the point on three planes"""
    m = lambda i, j, k: f[i] * (g[j] * h[k] - g[k] * h[j]) - f[j] * (g[i] * h[k] - g[k] * h[i]) + f[k] * (g[i] * h[j] - g[j] * h[i]); return [m(1, 2, 3) % Pr, -m(0, 2, 3) % Pr, m(0, 1, 3) % Pr, -m(0, 1, 2) % Pr]


def rank(R): return nmod_mat([[v % Pr for v in r] for r in R], Pr).rank() if R else 0


def bordered(q, B):
    """the determinant of the form on the space where the planes B are 0, up to a sign"""
    E = [[int(i == j) for j in range(4)] for i in range(4)]; k = len(B); return det([[value(q, E[i], E[j]) for j in range(4)] + [g[i] for g in B] for i in range(4)] + [list(g) + [0] * k for g in B])


def null(R, n):
    """a basis of the vectors v (n numbers) with R v = 0"""
    if not R: return [[int(i == j) for i in range(n)] for j in range(n)]
    B, r = nmod_mat([[v % Pr for v in x] for x in R], Pr).nullspace(); return [[int(B[i, j]) for i in range(n)] for j in range(r)]


def some(R, n, rnd):
    """a random solution"""
    B = null(R, n); co = [rnd.randrange(Pr) for _ in B]; return [sum(c * v for c, v in zip(co, x)) % Pr for x in zip(*B)]


def double(q, Y):
    """the double zero of q on the line of the points Y, if there is one"""
    u, v = value(q, Y[0], Y[0]), value(q, Y[0], Y[1]); return [(v * i - u * j) % Pr for i, j in zip(*Y)]


def line(H, w):
    """two points on the line of two planes"""
    B = null([H[c] for c in w], 4); assert len(B) == 2; return B


def tied(H, Z, Y, T):
    """the linear conditions on Q for the points X_z, and for the tangents at T_w"""
    return [rows(x, x) for x in (cross(*(H[c] for c in z)) for z in sorted(Z))] + [r for w in Y for y in Y[w] for r in [rows(T[w], y)]]


def fresh(Z, W, seed=0):
    """a random position with Z and W, the conditions have to be independent"""
    rnd = random.Random(repr((seed, sorted(Z), sorted(W)))); H = [[rnd.randrange(Pr) for _ in range(4)] for _ in range(6)]; Y = {w: line(H, w) for w in sorted(W)}; R = tied(H, Z, Y, {w: [(u + 7 * v) % Pr for u, v in zip(*Y[w])] for w in Y})
    if rank(R) != len(R): raise Bad('dependent conditions')
    return H, some(R, 10, rnd)


def spread(q, Z, W, n=16):
    """samples of the same component as q, where it is smooth"""
    rnd = random.Random(repr(q)); out = []
    for i in range(3 * n):
        H, f = q; Y = {w: line(H, w) for w in sorted(W)}; T = {w: double(f, Y[w]) for w in Y}; f = some(tied(H, Z, Y, T), 10, rnd); H = list(H); c = i % 6
        H[c] = some([cross(*(H[d] for d in z)) for z in sorted(Z) if c in z] + [y for w in Y if c in w for y in Y[w]], 4, rnd); q = H, f
        if not free(q, Z, W)[0]: raise Bad('a sample that is not smooth')
        if i % 3 == 2: out.append(q)
    return out


def flat(W, p):
    """the circles that touch both a and b (dir 0, 1), see 5."""
    a, b, D = p; t = {frozenset(w) for w in W}; return [c for c in range(6) if D < 2 and a != b and {frozenset((a, c)), frozenset((b, c))} <= t]


class Way:
    """the way of the position (H, q) along the pencil p, with polynomials in t:  f(x) for the event x = (the polynomial, a bound of the degree)"""
    def __init__(s, pos, Z, W, p):
        a, b, D = p; H, q = pos; s.Z, s.W, s.p, s.pos = Z, W, p, pos; s.move = D > 1; s.rnd = random.Random(repr((pos, p))); s.g = [s.rnd.randrange(Pr) for _ in range(4)]
        s.F = [0 if s.move else H[a][i] * H[b][j] + (i != j) * H[a][j] * H[b][i] for i, j in MON]; s.fix = (lambda c: b not in c or a in c) if s.move else (lambda c: a in c or b in c); s.S = []
        for c in flat(W, p):
            f = poly(lambda t: bordered(s.form(t), [s.h(c, t)]), 2); g = f.gcd(f.derivative())
            if g.degree() != 1 or (f % (g * g)) != 0: raise Bad('a circle that touches a and b')
            s.S.append(g)

    def form(s, t): return [(u + t * v) % Pr for u, v in zip(s.pos[1], s.F)]

    def h(s, c, t): a, b, _ = s.p; H = s.pos[0]; return [(u + t * v) % Pr for u, v in zip(H[b], H[a])] if s.move and c == b else H[c]

    def X(s, x, t): return cross(*(s.h(c, t) for c in x))

    def T(s, w): Y = [cross(s.pos[0][w[0]], s.pos[0][w[1]], g) for g in (s.g, [v * v % Pr for v in s.g])]; return double(s.pos[1], Y)

    def two(s, c): return [z for z in s.Z if set(c) <= set(z)]

    def f(s, x):
        a, b, _ = s.p; kind, c = x[0], x[-1]; by = []; Z, W, move, fix, form, h = s.Z, s.W, s.move, s.fix, s.form, s.h
        if kind == 'minor': f, n = lambda t: det([h(e, t) for e in c]), 1                     # b in c, a not in c
        elif kind == 'meet': f, n = (lambda t, T=s.T(c): sum(u * v for u, v in zip(h(b, t), T))), int(a not in c)
        elif kind == 'flip':
            f, n = (lambda t: value(form(t), s.X(c, t), s.X(c, t))), 0 if fix(c) else 1
            if move and not fix(c): y = [e for e in c if e != b]; n = 2 - (tuple(sorted([a] + y)) in Z); by = [('minor', tuple(sorted(z + (b,)))) for z in s.two(y) if a not in z]
        elif kind == 'touch': f, n = (lambda t, z=s.two(c)[0]: value(form(t), s.X(z, 0), cross(h(c[0], t), h(c[1], t), s.g))), int(not fix(c) and a != b)
        elif kind == 'pair': f, n = (lambda t: bordered(form(t), [h(e, t) for e in c])), 0 if fix(c) else 2 - any(set(w) == set(c) - {b} | {a} for w in W) if move else 1 + (a != b)
        elif kind == 'sphere': f, n = (lambda t: bordered(form(t), [])), 0 if move else 1 if a == b or (a, b) in W else 2
        elif kind == 'plane': f, n = (lambda t: bordered(form(t), [h(c, t)])), 2 * (c == b) if move else 0 if c in (a, b) else 1 if a == b or tuple(sorted((a, b, c))) in Z else 2
        f = poly(f, 3 if n else 1)
        if f == 0: raise Bad(f'{x} always')
        if f.degree() != n: raise Bad(f'the degree of {x}')                                    # at every sample the full degree: a zero that is lost to infinity proves nothing about generic points
        for y in by:
            g = s.f(y)[0]
            if (f % g) != 0: raise Bad(f'a factor of {x}')
            f //= g; n -= 1
        for g in s.S:
            while (f % g) == 0: f //= g; n -= 1
        return f, n

    def events(s):
        """all that can happen:  names for f.   'touch' = 'pair' for two circles of one z"""
        b = s.p[1]; U = []
        if s.move: U += [('minor', S) for S in V.SUB if not s.fix(S)] + [('meet', w) for w in s.W if b not in w]
        U += [('flip', x) for x in TRI if x not in s.Z and not any(len(s.two(c)) > 1 for c in itertools.combinations(x, 2)) and not (s.move and not s.fix(x) and any(set(w) <= set(x) for w in s.W))]
        return U + [('touch' if s.two(c) else 'pair', c) for c in PAIRS if c not in s.W and len(s.two(c)) < 2] + [('sphere',)] + [('plane', c) for c in range(6)]

    def single(s):
        """no two events at the same time, no event with a double zero;  two planes that touch the sphere at the same time do not matter"""
        U = [(*s.f(x), x[0] != 'plane', x) for x in s.events()] + [(g, 1, True, 'flat') for g in s.S]
        for f, n, e, x in U:
            if e and f.degree() > 0 and f.gcd(f.derivative()).degree() > 0: raise Bad(f'{x} twice')
        for (f, n, e, x), (g, m, d, y) in itertools.combinations(U, 2):
            if (e or d) and (f.gcd(g).degree() > 0 or f.degree() < n and g.degree() < m): raise Bad(f'{x} and {y} together')

    def at(s, x):
        """the positions with the event x (its times have to be numbers modulo Pr)"""
        f = s.f(x)[0]; T = [int(t) for t, _ in f.roots()]; assert all(f(t) == 0 for t in T); return [([[v % Pr for v in s.h(e, t)] for e in range(6)], s.form(t)) for t in T]


def free(pos, Z, W):
    """are the conditions R(X_z) = 0, R(T_w) = 0 on a form R independent?  And with those for the tangents?"""
    H, q = pos; Y = {w: line(H, w) for w in sorted(W)}; T = {w: double(q, Y[w]) for w in Y}; X = tied(H, Z, {}, {}); S = X + [rows(t, t) for t in T.values()]; return rank(S) == len(S), rank(tied(H, Z, Y, T)) == len(Z) + 2 * len(W)


def follow(P, Z, W, p, x):
    """samples after the event x, at least one for every component of the set of these positions, see 4."""
    out = []
    for q in P:
        w = [Way(r, Z, W, p) for r in spread(q, Z, W)]; A = [y.at(x) for y in w]; n = max(y.f(x)[0].degree() for y in w); good = [a for a in A if a]
        if n < 1: raise Bad(f'{x} never happens')
        if not good: raise Bad('no sample is left')
        out += good[0][:1] if n == 1 or any(y.f(x)[0].degree() == 2 and not a for y, a in zip(w, A)) else next(a for a in good if len(a) == 2)
    return out


# ---------------------------------------------------------------- the faces of a state

def special(A, Z, W):
    """{(circles, sides): face} of the faces Z and W of A;  None: they have a common vertex, so the state is impossible"""
    T = {}
    for m, F in A.faces():
        z = name(m, F)
        if z in Z and len(F) == 3 or z in W and len(F) == 2:
            if z in T: raise Bad(f'two faces {z}')
            T[z] = F
    if set(T) != set(Z) | set(W): raise Bad('a face is missing')
    if len({z for z, _ in T}) != len(T): raise Bad('two faces of the same circles')
    v = [A.G[c][(i + s) % len(A.G[c])][0] for F in T.values() for c, i, _ in F for s in (0, 1)]
    if any(v.count(x) != 2 for x in v): return None
    if any(set(w) <= set(z) for w, _ in W for z, _ in Z): return None
    return T


def remove(A, w):
    """the digon w disappears"""
    (F,) = (F for m, F in A.faces() if len(F) == 2 and name(m, F) == w); return V.collapse(A, F)


def crossing(A, W):
    """the pairs of circles that cross, not only touch"""
    t = {frozenset(w) for w, _ in W}; return {(c, d) for c in A.G for d in A.G if c != d and A.cross(c, d) and frozenset((c, d)) not in t}


def resolutions(A, T, W):
    """the arrangements in which some of the faces T are turned over (triangles) or removed (digons), A itself is the first one"""
    X = crossing(A, W)
    if any(not any((c, d) in X for d in A.G) for c in A.G): raise Bad('a circle that crosses no other one')
    tri = sorted(z for z in T if z not in W)
    for n in range(len(tri) + 1):
        for s in itertools.combinations(tri, n):
            B = A
            for z in s: B = V.flip(B, T[z])
            for m in range(len(W) + 1):
                for u in itertools.combinations(sorted(W), m):
                    C = B
                    for w in u: C = remove(C, w)
                    if not V.connected(C): raise Bad('a resolution that is not connected')
                    yield s + u, C


def can_end(A, T, W, p):
    """can the motion come to its end without an event?  Necessary conditions for the cells of the position, see 5."""
    a, b, D = p; own = {(c, i) for F in T.values() for c, i, _ in F}; dig = {(c, i): set(w[0]) - {c} for w in W for c, i, _ in T[w]}; Fs = []
    for m, F in A.faces():
        if name(m, F) in T and len(F) == len(name(m, F)[0]): continue
        n = [sum(c == e and (c, i) not in own for c, i, _ in F) - sum(dig.get((c, i)) == {e} for c, i, _ in F) for e in range(6)]; assert min(n) >= 0; Fs.append((m, n))
    assert len(Fs) == sum(map(len, A.G.values())) // 2 + 2 - len(T); sides = {m for m, _ in Fs}; X = crossing(A, W)
    for c in flat({w for w, _ in W}, p):
        if any(c in w and not {a, b} & set(w) for w, _ in W): raise Bad('a third circle that touches a circle which becomes flat')
        L = A.G[c]; n = len(L); (i,), (j,) = ([i for w in W if w[0] == tuple(sorted((c, e))) for d, i, _ in T[w] if d == c] for e in (a, b)); j = (j - i) % n; o = [L[(i + s) % n][1] for s in range(n)]
        assert o[0] == o[1] == a and o[j] == o[(j + 1) % n] == b
        u, v = (A.side(c, (i + 1) % n, e) for e in (a, b)); end = {a: u, b: 1 - v, **{d: e for _, d, e in (L[(i + s) % n] for s in range(2, j))}}      # the sides of the points of the line T T' after T'
        if (u == v) != (D == 0) or o[2:j] != o[j + 2:][::-1]: continue                          # the ball grows along c, or the wrong order
        out = {A.side(d, i, c) for d in A.G if d != c for i in range(len(A.G[d])) if any(A.G[d][x][1] != c for x in (i, (i + 1) % len(A.G[d])))}      # the sides of c with crossings of other circles
        if any((m[a] != m[b]) == (D == 0) and out <= {m[c]} and all(m[d] == e for d, e in end.items()) and tuple(v if e == c else 1 - v for e, v in enumerate(m)) in sides for m in sides): return True
    if D < 2:
        opposite = any(((m[a] != m[b]) == (D == 0)) and tuple(1 - x for x in m) in sides for m in sides)
        if a == b: return opposite if D else bool(T) or all(tuple(1 - x if c == a else x for c, x in enumerate(m)) in sides for m in sides)
        if (a, b) in X: return opposite
        two = {(m[a], m[b]) for m in sides}; assert len(two) == 3; mid = next(z for z in two if (1 - z[0], z[1]) in two and (z[0], 1 - z[1]) in two)
        return all((c, d) in X for c in A.G for d in A.G if c != d and not {c, d} & {a, b}) if (mid[0] != mid[1]) == (D == 0) else opposite
    return all(n[b] == 1 and n[a] <= 1 for m, n in Fs if (m[a] != m[b]) == (D == 2))


# ---------------------------------------------------------------- one step

def step(A, k, Z, W, P, p, dead):
    """{name of an event: the next state (A, k, Z, W, samples)} for all events that are possible;  dead(Arr, key): does the event lead to a dead node?"""
    a, b, D = p; z3 = {z for z, _ in Z}; w2 = {w for w, _ in W}
    if not (0 <= a < 6 and 0 <= b < 6 and D in (0, 1, 2, 3) and (a <= b if D < 2 else a != b)): raise Bad('pencil')
    if not all((a in z or b in z) if D < 2 else (b not in z or a in z) for z in z3 | w2): raise Bad('the pencil does not keep the state')
    T = special(A, Z, W)
    if T is None: raise Bad('faces with a common vertex')
    if not all(free(q, z3, w2)[0] for q in P): raise Bad('the conditions are not independent')
    for q in P: Way(q, z3, w2, p).single()
    if can_end(A, T, W, p): raise Bad('the pencil can end without an event')
    lists = []; pairs = lambda c: sum(set(c) <= set(z) for z in z3)
    for _, B in resolutions(A, T, W):
        E = {}
        for x, C, q in V.events(B, k, p, True)[1]: E.setdefault(x, []).append((C, q))
        for kind, c, _ in E:
            if kind == 'minor' and any(set(z) <= set(c) for z in z3): raise Bad('four circles through one point')
            if kind == 'collapse' and pairs(c): raise Bad('two circles can touch at a triple point')
            if kind == 'flip' and D > 1 and any(set(w) <= set(c) for w in w2): raise Bad('a circle can pass a point of contact')
            if kind == 'flip' and c in z3 or kind in ('collapse', 'create') and c in w2: raise Bad('an event of the state itself')
        lists.append(E)
    names = set.intersection(*map(set, lists)); out = {}
    for x in sorted(set.union(*map(set, lists)), key=repr):
        kind, c, m = x
        if kind == 'flip' and any(set(w) <= set(c) for w in w2): continue                    # impossible, see 3.
        if kind == 'flip' and any(pairs(d) > 1 for d in itertools.combinations(c, 2)): continue     # three zeros on a line
        if x not in names or any(all(dead(*y) for y in E[x]) for E in lists): continue
        if len(lists[0][x]) != 1: raise Bad(f'{x} is not unique')
        (C, q), = lists[0][x]
        if kind == 'minor': new = A, q, Z, W
        elif kind == 'flip': new = A, k, Z | {(c, m)}, W
        elif kind == 'collapse': new = A, k, Z, W | {(c, m)}
        else:
            if C is None: raise Bad('a create event without an arrangement')
            new = C, k, Z, W | {(c, tuple(1 - v if d in c else v for d, v in enumerate(m)))}
        if special(new[0], *new[2:]) is not None: out[x] = *new, P if kind == 'minor' else follow(P, z3, w2, p, ('flip' if kind == 'flip' else 'pair', c))
    return out


def drop(A, k, Z, W, P, c, turn):
    """the state without the condition c, on one of its sides"""
    if not all(free(q, {z for z, _ in Z}, {w for w, _ in W})[1] for q in P): raise Bad('the conditions are not independent')
    T = special(A, Z, W); y, = (y for y in Z | W if y[0] == c)
    if T is None: raise Bad('faces with a common vertex')
    if turn: A = V.flip(A, T[y]) if y in Z else remove(A, y)
    if not V.connected(A): raise Bad('not connected')
    Z, W = Z - {y}, W - {y}; return A, k, Z, W, [fresh({z for z, _ in Z}, {w for w, _ in W})]


def same(S, R):
    """is S the state R after a renumbering, with some of the triangles turned over?"""
    (A, k, Z, W), (B, q, Y, U) = S[:4], R[:4]; T = special(A, Z, W)
    if T is None or special(B, Y, U) is None: raise Bad('faces with a common vertex')
    if (len(Z), len(W)) != (len(Y), len(U)): return None
    for n in range(len(Z) + 1):
        for s in itertools.combinations(sorted(Z), n):
            C = A
            for z in s: C = V.flip(C, T[z])
            X = {(z, tuple(1 - v if c in z and (z, m) in s else v for c, v in enumerate(m))) for z, m in Z}
            for P, O in V.isos(C, B):
                I = {P[c]: c for c in range(6)}; f = lambda m: tuple(m[I[c]] if O[I[c]] == 1 else 1 - m[I[c]] for c in range(6)); g = lambda F: {(tuple(sorted(P[c] for c in z)), f(m)) for z, m in F}
                if V.carry(k, P, O) == q and g(X) == set(Y) and g(W) == set(U): return P, O
    return None


def check(S, tree, lemma, dead):
    """raises Bad if the tree does not show that the state S = (A, k, Z, W, samples) is dead;  lemma(id): the state that is excluded by a certificate, and the test for a sample"""
    if 'lemma' in tree:                                                                       # at the root S has the samples [fresh(set(), set())]
        R, test = lemma(tree['lemma']); m = same(S, R)
        if not m: raise Bad('the last state is not the one of the lemma')
        for H, q in S[4]: test(([H[m[0].index(c)] for c in range(6)], q))
    elif 'drop' in tree: check(drop(*S, tuple(tree['drop']), tree['turn']), tree['then'], lemma, dead)
    else:
        new = step(*S, tuple(tree['pencil']), dead); have = {(kind, tuple(c), None if m is None else tuple(m)): t for kind, c, m, t in tree['next']}
        for x, R in new.items():
            if x not in have: raise Bad(f'{x} is not excluded')
            check(R, have[x], lemma, dead)
