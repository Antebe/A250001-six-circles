"""keyverify.py: check of the flow rules for keys (proofs/keyflow/<id>.json.gz).

Setting.  A drawing of an arrangement T of six circles is a sphere Q = 0 (Q < 0 inside) with six planes h_c = 0, h_c < 0 on the disk of c.  Its key: the signs of the 15 minors [a b c d] of the h, up to a common sign.
A node is a pair (map B, key k); it is dead if B has no drawing with the key k.  An arrangement has no drawing if all its keys are dead.
Rule.  Start with a drawing of (B, k) in general position and move it along a pencil.  Something must happen: the first event leads to a drawing of another node, or the motion comes to its end without an event.
If the end is impossible and all possible first events lead to dead nodes, (B, k) is dead.  A small change of the drawing makes the first event simple, because the drawings of a node are an open set.
Pencils [a, b, dir]:
  dir 0, 1    the planes stay, Q_t = Q + t h_a h_b (dir 0) or Q - t h_a h_b (dir 1), a <= b, t > 0.  At a point with h_a h_b dir-sign < 0 the ball grows, with > 0 it shrinks; on a and b it does not move.  The key is constant.
              events, no circle of them is a or b:  a digon disappears or a triangle, whose triple point leaves the ball, is turned over (the ball shrinks there);  two circles without crossings that have both an edge at a face
              begin to cross, or a triangle, whose triple point enters the ball, is turned over (the ball grows there).  The triple point of three circles that cross pairwise is in the ball exactly if their disks have all 8 sets of sides.
  dir 2, 3    the sphere stays, h_b becomes h_b + t h_a (dir 2) or h_b - t h_a (dir 3), a != b, t > 0:  b moves to a.  Where h_a has the sign - (dir 2) or + (dir 3) the disk of b grows, elsewhere it shrinks.
              events with b and without a:  a digon or a triangle with an edge on b into which b moves disappears or is turned over;  b begins to cross a circle that has an edge at the same face, into which b moves (the key is constant);
              b meets the triple point of c, d, e outside of the sphere: the minor [b c d e] changes its sign, the map does not change;  only possible if [b c d e] + t s [a c d e] has a root t > 0 (s = 1 for dir 2, -1 for dir 3).
Ends without an event (no such drawing exists in the cases below, so 'end' is a necessary condition):
  Q + t F becomes singular at a finite t: a cone with the vertex K, F(K) < 0;  K and -K are limits of points of the sphere, so there are two faces with opposite sides for all six circles, and the ball grows at both.
  t goes to infinity, F = h_a^2: the ball becomes flat, every face has a partner with the same sides except that for a.
  t goes to infinity, F = h_a h_b, a and b do not cross and the ball grows between them: the ball becomes the wedge between two planes, and every line meets it: all other circles cross pairwise.
     (a, b cross: Q is indefinite on the line of a and b, and F has the signature (1, 1): Q + t F has another signature for large t, so the first case.   a, b do not cross, the ball shrinks between them: the first case.   F = -h_a^2: the first case.)
  dir 2, 3: b arrives at a.  b passes every point between the two circles, so every face between them has exactly one edge of b and one of a.

File: {"id", "class": "keyflow", "nodes": [..]}, every node {"map": B, "key": "+-..", "why": .., ..}, dead by
  "box"     the file nodes/<B>_<key>.json.gz: {"map", "key", "parts": [{"perm", "cases"}]}, the certificate of tanverify.py for this key alone
  "map"     B has no drawing at all (the lists data/arr_6.txt, verified_6.txt, undecided_6.txt);  not for maps with a file of this class, so the files of this class never use each other
  "none"    the key is not one of the keys of B: "perm" = the gauge without it
  "rule"    "pencil": [a, b, dir], "to": the maps after the events.   All events are computed here, and each has to lead to a node before this one.
  "limit"   "steps", "to", "lemma": a chain of pencils that ends in a position with five triple points that does not exist (limit.py, fivept.py)
  "degen"   "tree", "to": a tree of pencils whose ends are positions with triple points and touching circles that do not exist (degen.py, touchpt.py)
Prints "6 <id> keyflow" for every verified id.      usage: keyverify.py < ids      env CERTDIR (proofs/keyflow)"""
import sys, os, json, gzip, itertools, subprocess
if not __debug__: raise SystemExit('keyverify: python -O removes the assertions, run without it')
CERTDIR = os.environ.get('CERTDIR', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'proofs', 'keyflow')); SUB = list(itertools.combinations(range(6), 4)); POS = {s: i for i, s in enumerate(SUB)}


class Arr:
    """a labelled arrangement.  G[c]: the crossings of the circle c in the order in which the boundary of its disk is run through, disk on the left: (vertex, other circle, 1: the circle enters the disk of the other one, 0: it leaves);
    N[c, d]: 1 if c is in the disk of d, 0 if not, for circles that do not cross"""
    def __init__(s, G, N): s.G, s.N = G, N; s.at = {(v, c): i for c, L in G.items() for i, (v, _, _) in enumerate(L)}

    def cross(s, c, d): return any(o == d for _, o, _ in s.G[c])

    def side(s, c, i, d):
        """is the edge i of c (from crossing i to i + 1) in the disk of d?"""
        if not s.cross(c, d): return s.N[c, d]
        L = s.G[c]
        while L[i][1] != d: i -= 1                                                         # the last crossing with d (index < 0: from the end of the list)
        return L[i][2]

    def faces(s):
        """[(sides, [(circle, edge, forward)])]: a face is on the left of its edges;  at every crossing the way goes on to the left"""
        todo = {(c, i, f) for c, L in s.G.items() for i in range(len(L)) for f in (1, 0)}; out = []
        while todo:
            x = min(todo); F = []
            while x in todo:
                todo.remove(x); F.append(x); c, i, f = x; L = s.G[c]; v, d, e = L[(i + 1) % len(L) if f else i]; j = s.at[v, d]
                x = (d, j, 1) if e != f else (d, (j - 1) % len(s.G[d]), 0)                 # forward and c leaves d, or backward and c enters d: d goes to the left there
            assert x == F[0]; c, i, f = x; m = tuple(f if d == c else s.side(c, i, d) for d in range(6))
            assert all((g if d == b else s.side(b, j, d)) == m[d] for b, j, g in F for d in range(6)); out.append((m, F))
        assert len(out) == sum(map(len, s.G.values())) // 2 + 2; return out


def read(ids):
    """{id: Arr} of maps of the list (angdump)"""
    r = subprocess.run(['./angdump4', '6'], input=''.join(f'{i}\n' for i in ids), capture_output=True, text=True, check=True).stdout; res = {}
    for l in r.splitlines():
        p = l.split()
        if p[0] == 'A': C, E, X, W, i = {}, {}, {}, {}, int(p[1])
        elif p[0] == 'C': C[int(p[1])] = [int(v) for v in p[2:]]
        elif p[0] == 'T': E[int(p[1]), int(p[2])] = int(p[4])
        elif p[0] == 'X': X[int(p[1])] = (int(p[2]), int(p[3]))
        elif p[0] == 'S': W[int(p[1]), int(p[2])] = int(p[3])
        elif p[0] == 'E':
            G = {c: [(v, sum(X[v]) - c, E[v, c]) for v in L] for c, L in C.items()}; assert all(E[v, a] != E[v, b] for v, (a, b) in X.items())
            N = {}
            for c, L in C.items():
                for d in range(6):
                    if d != c and not any(o == d for _, o, _ in G[c]): z = {W[v, d] for v in L}; assert len(z) == 1; N[c, d] = z.pop()
            res[i] = Arr(G, N)
    return res


def isos(A, B):
    """all isomorphisms of two connected arrangements: [(perm, ori)], perm[c] the circle of B, ori[c] = -1 if the disk goes to the other side;  mirror images are allowed"""
    out = []
    if sorted(map(len, A.G.values())) != sorted(map(len, B.G.values())): return out
    for m in (1, -1):
        for q in B.G:
            for j in range(len(B.G[q])):
                for d in (1, -1):
                    P, O, at, st = {0: q}, {0: m * d}, {0: (0, j)}, [0]; ok = len(A.G[0]) == len(B.G[q])       # the disks are on the left in A and in B: ori -1 or a mirror image reverses the direction, both together do not
                    while st and ok:
                        c = st.pop(); i0, j0 = at[c]; L, M = A.G[c], B.G[P[c]]; k = m * O[c]
                        for t in range(len(L)):
                            v, a, e = L[(i0 + t) % len(L)]; w, b, f = M[(j0 + k * t) % len(M)]; o = m * O[c] * (1 if e == f else -1)
                            if a not in P:
                                if b in P.values() or len(A.G[a]) != len(B.G[b]): ok = False; break
                                P[a], O[a], at[a] = b, o, (A.at[v, a], B.at[w, b]); st.append(a)
                            elif P[a] != b or O[a] != o or (A.at[v, a] - at[a][0] - m * o * (B.at[w, b] - at[a][1])) % len(A.G[a]): ok = False; break
                    if ok and len(P) == 6 and all(B.N[P[c], P[e]] == (x if O[e] == 1 else 1 - x) for (c, e), x in A.N.items()): out.append((tuple(P[c] for c in range(6)), tuple(O[c] for c in range(6))))
    return out


def norm(k): return ''.join('+' if x == k[0] else '-' for x in k)


def carry(k, P, O):
    """the key of the image"""
    r = [None] * 15
    for i, S in enumerate(SUB):
        L = [P[c] for c in S]; s = (-1) ** sum(a > b for a, b in itertools.combinations(L, 2))
        for c in S: s *= O[c]
        r[POS[tuple(sorted(L))]] = (k[i] == '+') == (s == 1)
    return norm(r)


def minor(k, L): return (1 if k[POS[tuple(sorted(L))]] == '+' else -1) * (-1) ** sum(a > b for a, b in itertools.combinations(L, 2))


# ---------------------------------------------------------------- the events; every one gives a new labelled arrangement with the same planes

def connected(A):
    seen, st = {0}, [0]
    while st: new = {o for _, o, _ in A.G[st.pop()]} - seen; seen |= new; st += new
    return len(seen) == 6


def flip(A, F):
    """a triangle is turned over: on each of its circles two crossings that follow each other change their places"""
    G = {c: list(L) for c, L in A.G.items()}
    for c, i, _ in F: j = (i + 1) % len(G[c]); G[c][i], G[c][j] = G[c][j], G[c][i]
    return Arr(G, A.N)


def collapse(A, F):
    """a digon of c and d disappears: they do not cross any more;  c is now where its other edges are: not where its edge at the digon is"""
    (c, i, _), (d, j, _) = F; N = dict(A.N); G = {x: [y for y in L if {x, y[1]} != {c, d}] for x, L in A.G.items()}; N[c, d] = 1 - A.side(c, i, d); N[d, c] = 1 - A.side(d, j, c); return Arr(G, N)


def create(A, x, y):
    """the circles c and d of the edges x and y of one face begin to cross there.  The new digon is on the other side of both edges: c goes over the edge of d and comes back"""
    (c, i, f), (d, j, g) = x, y; G = {z: list(L) for z, L in A.G.items()}; u, v = 'u', 'v'; a = 1 - A.N[c, d]; b = 1 - A.N[d, c]      # in the digon c is on the other side of d than before
    G[c][i + 1:i + 1] = [(u, d, a), (v, d, 1 - a)]; first = u if b == 1 - a else v; G[d][j + 1:j + 1] = [(first, c, b), (v if first == u else u, c, 1 - b)]      # at a crossing one of the two enters and the other one leaves
    N = {z: w for z, w in A.N.items() if set(z) != {c, d}}; return Arr(G, N)


def events(A, k, p, names=False):
    """(can the pencil end without an event, [(Arr or None: not connected, key)]);  names: with (kind, circles, sides of the face) before it, for limit.py"""
    a, b, D = p; Fs = A.faces(); sides = {m for m, _ in Fs}; out = []; X = {(c, d) for c in A.G for d in A.G if c != d and A.cross(c, d)}; inner = lambda c, d, e: len({(m[c], m[d], m[e]) for m in sides}) == 8
    if D < 2:
        up = lambda m: (m[a] != m[b]) == (D == 0)                                          # the ball grows at the points of the sphere with these sides
        opposite = any(up(m) and tuple(1 - x for x in m) in sides for m in sides)          # up() is the same for both
        if a == b: end = opposite if D else all(tuple(1 - x if c == a else x for c, x in enumerate(m)) in sides for m in sides)
        elif (a, b) in X: end = opposite
        else:
            two = {(m[a], m[b]) for m in sides}; assert len(two) == 3; mid = next(z for z in two if (1 - z[0], z[1]) in two and (z[0], 1 - z[1]) in two)
            end = all((c, d) in X for c in A.G for d in A.G if c != d and not {c, d} & {a, b}) if (mid[0] != mid[1]) == (D == 0) else opposite
        allowed = lambda E: a not in E and b not in E; into = None
    else:
        s = 1 if D == 2 else -1; between = lambda m: (m[a] != m[b]) == (D == 2); end = all([c for c, _, _ in F].count(z) == 1 for m, F in Fs if between(m) for z in (a, b))
        allowed = lambda E: b in E and a not in E; into = lambda m: m[b] != ((m[a] == 1) == (D == 2))     # b moves into the face: it is outside and the disk grows there, or inside and the disk shrinks there
        for R in itertools.combinations([c for c in range(6) if c not in (a, b)], 3):
            if minor(k, (b,) + R) == -s * minor(k, (a,) + R): q = list(k); i = POS[tuple(sorted((b,) + R))]; q[i] = '-' if q[i] == '+' else '+'; out.append((('minor', SUB[i], None), A, norm(q)))
    for m, F in Fs:
        c = [x[0] for x in F]; grow, shrink = (up(m), not up(m)) if D < 2 else (into(m), into(m))
        if len(F) == 3 and allowed(c): assert len(set(c)) == 3; (shrink if inner(*c) else grow) and out.append((('flip', tuple(sorted(c)), m), flip(A, F), k))
        if len(F) == 2 and allowed(c) and shrink: out.append((('collapse', tuple(sorted(c)), m), collapse(A, F), k))
        if grow: out += [(('create', tuple(sorted((x[0], y[0]))), m), create(A, x, y), k) for x, y in itertools.combinations(F, 2) if x[0] != y[0] and (x[0], y[0]) not in X and allowed((x[0], y[0]))]
    return end, [((n,) if names else ()) + (B if connected(B) else None, q) for n, B, q in out]


# ---------------------------------------------------------------- the file

class Bad(Exception): pass


def verify(i, ST):
    """error text or None"""
    try: dead, keys = nodes(i, ST); r = keys(i, tuple(range(6))); return None if r and all((i, k) in dead for k in r) else 'a key is not refuted'
    except Bad as e: return str(e)


def nodes(i, ST):
    """the dead nodes of the file of i, and the function that finds the keys of a map"""
    import hyp_lp, subdiv, tanverify as TV; subdiv.VSPLIT = 0
    try: D = json.load(gzip.open(f'{CERTDIR}/{i}.json.gz', 'rt'))
    except Exception: raise Bad('no readable certificate file')
    if type(D) is not dict or D.get('id') != i or D.get('class') != 'keyflow': raise Bad('id / class mismatch')
    ids = {i} | {n['map'] for n in D['nodes']} | {B for n in D['nodes'] for B in n.get('to', ())}; M = read(sorted(ids)); BL = hyp_lp.blocks(sorted(ids), 6); dead = set(); gone = set(); K = {}

    def keys(B, p):
        """the keys of B in a gauge, with the signs of the text"""
        if (B, p) not in K:
            err, r = TV.part(BL[B], p, [])
            if err: raise Bad(err)
            K[B, p] = {norm(x) for x in r}
        return K[B, p]

    for n in D['nodes']:
        B, k, w = n['map'], n['key'], n['why']
        if len(k) != 15 or norm(k) != k: raise Bad('bad key')
        if w == 'map':
            if B in ST or os.path.exists(f'{CERTDIR}/{B}.json.gz'): raise Bad(f'map {B} is not excluded by another proof')
            gone.add(B); continue
        if w == 'none':
            if k in keys(B, tuple(n['perm'])): raise Bad(f'{B} has the key {k}')
        elif w == 'box':
            N = json.load(gzip.open(f'{CERTDIR}/nodes/{B}_{k}.json.gz', 'rt'))
            if N['map'] != B or N['key'] != k: raise Bad('node file')
            for q in N['parts']:
                err, r = TV.part(BL[B], q['perm'], q['cases'])
                if err: raise Bad(f'node {B} {k}: {err}')
                if {norm(x): v for x, v in r.items()}.get(k): break
            else: raise Bad(f'node {B} {k} is not refuted')
        elif w == 'rule':
            a, b, d = p = tuple(n['pencil'])
            if not (0 <= a < 6 and 0 <= b < 6 and d in (0, 1, 2, 3) and (a <= b if d < 2 else a != b)): raise Bad('pencil')
            end, L = events(M[B], k, p)
            if end: raise Bad(f'{B} {k} {p}: the pencil can end without an event')
            for A, q in L:
                if A is None: raise Bad(f'{B} {k} {p}: an arrangement that is not connected')
                for C in [B] + n['to']:
                    x = isos(A, M[C])
                    if x: break
                else: raise Bad(f'{B} {k} {p}: an event leads to a map that is not named')
                if C not in gone and not any((C, carry(q, *y)) in dead for y in x): raise Bad(f'{B} {k} {p}: {C} {carry(q, *x[0])} is not dead')
        elif w in ('limit', 'degen'):
            import limit, fivept, degen, touchpt

            def leads(A, q):
                x = A and next((x for C in [B] + n['to'] for x in [[(C, *y) for y in isos(A, M[C])]] if x), None)
                return bool(x) and (x[0][0] in gone or any((C, carry(q, P, O)) in dead for C, P, O in x))
            try:
                if w == 'limit': limit.check(M[B], k, n['steps'], fivept.proved(n['lemma']), leads)
                else: degen.check((M[B], k, frozenset(), frozenset(), [degen.fresh(set(), set())]), n['tree'], touchpt.proved, leads)
            except limit.Bad as e: raise Bad(f'{B} {k}: {e}')
        else: raise Bad('unknown reason')
        dead.add((B, k))
    return dead, keys


def lists():
    """the maps that have a drawing or are not decided"""
    return {int(l.split()[0]) for l in open('data/verified_6.txt') if l.strip()} | {int(l.split()[-1]) for l in open('data/undecided_6.txt') if l.strip()}


if __name__ == '__main__':
    ids = [int(l) for l in sys.stdin if l.strip()]; bad = 0; ST = lists()
    for i in ids:
        try: err = verify(i, ST)
        except Exception as e: err = f'{type(e).__name__}: {e}'
        if err: bad += 1; print(i, 'NOT verified:', err, file=sys.stderr)
        else: print(6, i, 'keyflow', flush=True)
    sys.exit(bad > 0)
