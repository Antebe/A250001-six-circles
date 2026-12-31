"""limit.py: nodes of proofs/keyflow that are dead because a chain of motions ends in a position with five triple points that does not exist ("why": "limit").

Setting (see keyverify.py).  p = (Q, h): a sphere Q = 0 and six planes.  A state is (A, k, Z): a labelled arrangement A, a key k and a set Z of triangular faces of A without common vertices, given by their circles and their sides (A can have several faces with the same circles;  Z has not).
We write z also for the three circles.  p realizes the state if the three circles of every z in Z pass through one point, no other three do, no two circles touch, the key is k, and for all signs (e_z) a small change Q + r R with sign R(X_z) = e_z (X_z = the triple point)
gives the arrangement A in which the faces z with one of the signs are turned over (the resolutions of the state; all 2^|Z| occur, because the forms R -> R(X_z) are independent, see 1).  The state is dead if no p realizes it.
1. M_Z = all p with Q(X_z) = 0 for z in Z, over the planes without a zero minor.  The X_z are different points of a sphere, at most five; the squares X_z^2 are linearly independent: a line meets a sphere in at most two points, so for every one of
   the points two planes contain the other four and not this one.  So over the planes with this property (all real positions have it) M_Z is a vector bundle, irreducible, and the positions that realize a state are an open set of its real points.
2. Pencils that keep Z.  dir 0, 1 (Q + t h_a h_b, Q - t h_a h_b): a or b is in every z.  dir 2, 3 (b moves to a): every z with b contains a.  Then the points X_z do not move at all, and the form Q_t has the same zeros X_z.
3. The first event x of the motion of p is one of: Q(X_R) = 0 for a triple R not in Z;  two circles c, d with {c, d} in no z touch;  a minor becomes 0 (dir 2, 3);  or c, d with {c, d} in z touch at X_z.
   The last one is excluded as follows (by 4. it is alone at its time).  Let R(X_z) have the sign for which X_z is outside.  The third circle of z crosses the common tangent of c and d, and no fourth circle goes through X_z.  So no circle
   comes to the small digon of c and d, {c, d} is a digon of this resolution and disappears: this is in the list of the events of the resolution.  If a resolution has such an event the pencil is refused.
   A minor S = 0, S contains a z in Z (four circles through a point), is refused, too.
   Two circles c, d in two z of Z do not touch and do not get another point Q(X_R) = 0, c, d in R:  Q would have three zeros on the line L of c and d (or one double and one simple zero) and so be 0 on L, but a sphere contains no line.
4. For generic p the first event is the only one at its time.  Let E_x be the set of the p in M_Z with the event x.  It has the codimension 1, and the points that matter are on one irreducible component:
     x = R:  E_x = M_{Z + R}, at most five triples.
     x = a minor S:  the planes with S = 0 are irreducible, the X_z are different (they did not move), so it is the same bundle over another base.
     x = c, d touch:  the forms of M_Z restricted to the line L of c and d;  if they are all quadratic forms on L for some planes, the forms with a double zero are irreducible over the generic planes;  over other planes there is no
       component, because at a real point there is a form R in the bundle with R(T) != 0 at the point T of contact (1. for the points X_z, T), and the discriminant is not constant 0 on the fibre.
     x = c, d touch at X_z:  Q(X_z, Y) = 0 for another point Y of L, one more linear equation, so again a vector bundle.
   So if ONE position on E_x (over planes where all this holds) has no other event, the positions with x and another event have codimension 2 in M_Z, and the p whose pencil meets them are not all of an open set.  `alone` looks for such a
   position with random integers.  The other events are: all other triples, minors, pairs, and in addition a plane or Q itself becomes singular (det = 0).
   This is tested for all events x in the list of ANY resolution and for all touches at the X_z.  Take a generic p that realizes the state, whose pencil does not come to an end without event, and let Y be the set of the events at the first time.
   In the resolution with all X_z outside the first event of p + r R, r small, is one of Y, so it is in the list of this resolution (a touch at an X_z is in it as the end of a digon, see 3., and refused).  So this event is alone:  Y = {x}, and p* is
   on E_x with nothing else.  Two circles that touch at p* are transversal to the motion, and Q(X_R) and the minors change their signs.  Then p* + r R with small R and the signs e_z is a position of every resolution whose first event is x too:
   so x is in the list of the events of every resolution, with the same kind, the same circles and the same sides of the face.  Hence: x is impossible if some resolution does not have it, or if for some resolution all events with this name
   lead to dead nodes.
5. Ends without an event (keyverify.py): with the cells of p instead of the faces: the faces of A without the z in Z, and without the edges that belong to them.  They are faces of all resolutions.
     Q_t becomes singular with the vertex K:  all h_c(K) != 0 for generic p.  Proof for the case that the X_z are linearly independent vectors (|Z| <= 3: always, |Z| = 4: `alone` tests it).  The planes are fixed, Q varies in the space V of dimension
     10 - |Z|.  The singular forms in V with the vertex K are given by the 4 equations Q(K, .) = 0; they are independent on V if no form K Y != 0 is in the span of the X_z^2, and because the X_z are independent such a form of rank <= 2 is a
     combination of two X_z^2 and K is on the line of two X_z (K = X_z is impossible because F(X_z) = 0, F(K) < 0), then one equation is lost.  So h_c(K) = 0 leaves a set of dimension 2 + (10 - |Z| - 4) or 1 + (10 - |Z| - 3), and with t one more: less than dim V.
     The vertex K is the only one (Q on every plane c has the signature (2, 1), so its rank is >= 3), and Q_t does not shrink to a point.  For |Z| = 4 the independence at one position gives it for all p outside of a closed subset.
     Q + t h_a^2, t -> infinity:  the cells on both sides of the plane a become the cells of the chords of the other circles in the disk a.  Every cell has its partner for Z = {}.  For Z != {} the pencil is refused: if a is in z = {a, c, d} the second
     crossing of c and d comes to X_z only at t = infinity, and the cell between them has no partner.
     Q + t h_a h_b, growing between a and b that do not cross:  every line L_cd meets the wedge, so all other circles cross pairwise.
     b arrives at a:  the cells between a and b become a thin strip or two;  every other circle through the strip crosses it, so every cell between has one edge of b, and one of a or (between two circles that meet in an X_z on a) none.
6. Chain.  State 0 is (B, k, {}).  Step: a pencil that cannot end, all first events except one are impossible, this one is x:
     x = R, a triangle of A without a vertex of the z in Z, the only face with this name:  then p* realizes (A, k, Z + R).
     x = a minor S:  after it p realizes (A, k', Z).
   So if the state of the step is not dead, the next one is not dead.  The last state has five triple points and is one of the states of fivept.py (after a renumbering and with some of the faces turned over), which are dead.  So (B, k) is dead.

Node: {"map", "key", "why": "limit", "to": [maps], "steps": [{"pencil": [a, b, dir], "next": ["flip", [c, d, e], [sides]] or ["minor", [b, c, d, e]]}], "lemma": id}"""
import itertools, random
from flint import fmpz_mat, fmpq_mat, fmpq
import keyverify as V

TRI = list(itertools.combinations(range(6), 3)); PAIRS = list(itertools.combinations(range(6), 2)); MON = list(itertools.combinations_with_replacement(range(4), 2))


class Bad(Exception): pass


# ---------------------------------------------------------------- the positions with one event

def cof(H): return [(-1) ** j * int(fmpz_mat([[r[i] for i in range(4) if i != j] for r in H]).det()) for j in range(4)]


def value(q, X, Y): return sum(v * (X[i] * Y[j] + X[j] * Y[i]) for v, (i, j) in zip(q, MON))      # 2 Q(X, Y) for the symmetric matrix with q_ii on the diagonal, q_ij / 2 beside it


def rows(X, Y): return [X[i] * Y[j] + X[j] * Y[i] for i, j in MON]


def kernel(R):
    """an integer basis of the forms q with value 0 for the rows R"""
    N, r = fmpz_mat(R).nullspace(); return [[int(N[i, j]) for i in range(10)] for j in range(r)]


def gram(q, B): return fmpz_mat([[value(q, x, y) for y in B] for x in B])


def alone(Z, x, tries=30):
    """is there a position over Z with the event x and no other one?"""
    rnd = random.Random(repr((sorted(Z), x))); I = lambda n=9: rnd.randint(-n, n); kind, S = x
    for _ in range(tries):
        H = [[I() for _ in range(4)] for _ in range(6)]
        if kind == 'minor': m = [I(3) for _ in range(3)]; H[S[3]] = [sum(u * H[c][i] for u, c in zip(m, S)) for i in range(4)]
        if any((int(fmpz_mat([H[c] for c in s]).det()) == 0) != (kind == 'minor' and s == S) for s in V.SUB): continue
        X = {t: cof([H[c] for c in t]) for t in TRI}; W = sorted(Z) + ([S] if kind == 'flip' else [])
        if fmpz_mat([X[z] for z in sorted(Z)] or [[1, 0, 0, 0]]).rank() != max(len(Z), 1): continue                        # linearly independent (5.)
        L = lambda c, d: [[int(v) for v in col] for col in line(H[c], H[d])]; R = [rows(X[z], X[z]) for z in W]
        if kind == 'pair':
            P, U = L(*S); k = I(5); T = [p + k * u for p, u in zip(P, U)]
            if fmpz_mat([[value(q, *y) for y in ((P, P), (P, U), (U, U))] for q in kernel(R) if R] if R else [[1, 0, 0], [0, 1, 0], [0, 0, 1]]).rank() != 3: continue          # all forms on the line
            R += [rows(T, T), rows(T, U if fmpz_mat([T, U]).rank() == 2 else P)]
        if kind == 'touch': z, = (z for z in Z if set(S) <= set(z)); R.append(rows(X[z], next(Y for Y in L(*S) if fmpz_mat([X[z], Y]).rank() == 2)))
        N = kernel(R) if R else [[int(i == j) for i in range(10)] for j in range(10)]
        if len(N) != 10 - len(R): continue
        q = [sum(c * v for c, v in zip(co, col)) for co in [[I(5) for _ in N]] for col in zip(*N)]
        if gram(q, [[int(i == j) for i in range(4)] for j in range(4)]).det() == 0: continue
        if any(value(q, X[t], X[t]) == 0 for t in TRI if t not in W): continue
        if any((gram(q, L(*c)).det() == 0) != (kind in ('pair', 'touch') and c == S) for c in PAIRS): continue
        if any(gram(q, plane(H[c])).det() == 0 for c in range(6)): continue
        return True
    return False


def null(R):
    N, r = fmpz_mat(R).nullspace(); return [[int(N[i, j]) for i in range(4)] for j in range(r)]


def line(g, h): B = null([g, h]); assert len(B) == 2; return B


def plane(g): B = null([g]); assert len(B) == 3; return B


# ---------------------------------------------------------------- one step

def name(m, F): return tuple(sorted(x[0] for x in F)), tuple(m)


def triangles(A, Z):
    """{z: face} of the faces Z of A, z = (circles, sides)"""
    T = {}
    for m, F in A.faces():
        z = name(m, F)
        if len(F) == 3 and z in Z:
            if z in T: raise Bad(f'two faces {z}')
            T[z] = F
    if set(T) != set(Z): raise Bad('a triangle is missing')
    if len({z for z, _ in Z}) != len(Z): raise Bad('two points of the same circles')
    v = [A.G[c][(i + s) % len(A.G[c])][0] for F in T.values() for c, i, _ in F for s in (0, 1)]
    if any(v.count(x) != 2 for x in v): raise Bad('triangles with a common vertex')
    return T


def resolutions(A, T):
    """[(faces, arrangement)]: some of the faces T are turned over"""
    for n in range(len(T) + 1):
        for s in itertools.combinations(sorted(T), n):
            B = A
            for z in s: B = V.flip(B, T[z])
            yield s, B


def can_end(A, T, p):
    """can the motion come to its end without an event?  Necessary conditions for the cells of the position"""
    a, b, D = p; own = {(c, i) for F in T.values() for c, i, _ in F}; Fs = [(m, [x for x in F if x[:2] not in own]) for m, F in A.faces() if name(m, F) not in T]
    assert len(Fs) == sum(map(len, A.G.values())) // 2 + 2 - len(T); sides = {m for m, _ in Fs}; X = {(c, d) for c in A.G for d in A.G if c != d and A.cross(c, d)}
    if D < 2:
        opposite = any(((m[a] != m[b]) == (D == 0)) and tuple(1 - x for x in m) in sides for m in sides)
        if a == b: return opposite if D else bool(T) or all(tuple(1 - x if c == a else x for c, x in enumerate(m)) in sides for m in sides)
        if (a, b) in X: return opposite
        two = {(m[a], m[b]) for m in sides}; assert len(two) == 3; mid = next(z for z in two if (1 - z[0], z[1]) in two and (z[0], 1 - z[1]) in two)
        return all((c, d) in X for c in A.G for d in A.G if c != d and not {c, d} & {a, b}) if (mid[0] != mid[1]) == (D == 0) else opposite
    return all([c for c, _, _ in F].count(b) == 1 and [c for c, _, _ in F].count(a) <= 1 for m, F in Fs if (m[a] != m[b]) == (D == 2))


def step(A, k, Z, p, nxt, dead):
    """the next state (A, k, Z);  dead(Arr, key): does the event lead to a dead node?"""
    a, b, D = p
    if not (0 <= a < 6 and 0 <= b < 6 and D in (0, 1, 2, 3) and (a <= b if D < 2 else a != b)): raise Bad('pencil')
    if not all((a in z or b in z) if D < 2 else (b not in z or a in z) for z, _ in Z): raise Bad('the pencil does not keep the triple points')
    if len(Z) > 4: raise Bad('too many triple points')
    T = triangles(A, Z); W = {z for z, _ in Z}
    if can_end(A, T, p): raise Bad('the pencil can end without an event')
    lists = []
    for _, B in resolutions(A, T):
        E = {}
        for x, C, q in V.events(B, k, p, True)[1]: E.setdefault(x, []).append((C, q))
        for kind, c, _ in E:
            if kind == 'minor' and any(set(z) <= set(c) for z in W): raise Bad('four circles through one point')
            if kind == 'collapse' and any(set(c) <= set(z) for z in W): raise Bad('two circles can touch at a triple point')
        lists.append(E)
    names = set.intersection(*map(set, lists)); twice = {c for c in PAIRS if sum(set(c) <= set(z) for z in W) > 1}; nxt = (nxt[0], tuple(nxt[1]), tuple(nxt[2]) if nxt[0] == 'flip' else None)
    if nxt not in names: raise Bad('the next event is not possible')
    if any(sum(set(c) <= set(z) for z in W) == 1 and not alone(W, ('touch', c)) for c in PAIRS): raise Bad('no position with a touch at a triple point alone')
    for x in set.union(*map(set, lists)):
        if x[0] == 'flip' and x[1] in W: raise Bad('a triple point is turned over')
        if x[0] == 'flip' and any(set(c) <= set(x[1]) for c in twice):                       # impossible, see 3.
            if x == nxt: raise Bad('three triple points on a line')
            continue
        if Z and not alone(W, ('pair' if x[0] in ('collapse', 'create') else x[0], x[1])): raise Bad(f'no position with {x} alone')
        if x in names and x != nxt and not any(all(dead(*y) for y in E[x]) for E in lists): raise Bad(f'{x} does not lead to a dead node')
    if nxt[0] == 'minor': (_, q), = lists[0][nxt]; return A, q, Z
    if nxt[0] != 'flip': raise Bad('the next event')
    triangles(A, Z | {nxt[1:]}); return A, k, Z | {nxt[1:]}


def same(A, k, Z, B, q, Y):
    """is (A, k, Z) the state (B, q, Y) after a renumbering, with some of the faces turned over?"""
    triangles(B, Y); to = {tuple(m) for m, _ in B.faces()}                                      # the names in Y are unique in B
    for s, C in resolutions(A, triangles(A, Z)):
        X = {(z, tuple(1 - v if c in z else v for c, v in enumerate(m)) if (z, m) in s else m) for z, m in Z}
        for P, O in V.isos(C, B):
            I = {P[c]: c for c in range(6)}; f = lambda m: tuple(m[I[c]] if O[I[c]] == 1 else 1 - m[I[c]] for c in range(6)); assert {f(m) for m, _ in C.faces()} == to
            if V.carry(k, P, O) == q and {(tuple(sorted(P[c] for c in z)), f(m)) for z, m in X} == set(Y): return True
    return False


def check(A, k, steps, lemma, dead):
    """raises Bad if the chain does not show that (A, k) is dead;  lemma: (Arr, key, faces)"""
    Z = frozenset()
    for s in steps: A, k, Z = step(A, k, Z, tuple(s['pencil']), s['next'], dead)
    if not same(A, k, Z, *lemma): raise Bad('the last state is not the one of the lemma')
