"""arr.py -- labelled arrangements of six circles, written for the review of the end states (no import from the repository).

A labelled arrangement:  cyc[c] = the crossings met by the circle c when it is run once with its disc on the LEFT
(seen from outside of the sphere), each as (v, d, e):  v = name of the vertex, d = the other circle, e = 1 if c enters the disc of d
there and 0 if it leaves it.   inside[c, d] (for circles that do not cross) = 1 if c lies in the disc of d.

The labels (which circle is number 0..5, which side is its disc) are those the certificates refer to; they were written once
by the repository's program angdump4 to data/maps.json (dump_maps.py), and compared with the arrangement of the same index in
data/arr_6.txt by canonical forms computed with another program (independent-check/tool.cpp, copy in ../keyflow/bin/tool)."""
import itertools, json, os

HERE = os.path.dirname(os.path.abspath(__file__))
C6 = range(6)
PAIRS = list(itertools.combinations(C6, 2)); TRIPLES = list(itertools.combinations(C6, 3)); QUADS = list(itertools.combinations(C6, 4))
QPOS = {q: i for i, q in enumerate(QUADS)}


def perm_sign(L):
    """sign of the permutation that sorts L"""
    return -1 if sum(a > b for a, b in itertools.combinations(L, 2)) % 2 else 1


def key_sign(key, L):
    """the sign that the key gives to det[h_L0, h_L1, h_L2, h_L3], L four different circles in any order (up to one common sign)"""
    return (1 if key[QPOS[tuple(sorted(L))]] == '+' else -1) * perm_sign(L)


class Bad(Exception): pass


class Arrangement:
    def __init__(s, cyc, inside):
        s.cyc = {c: [tuple(t) for t in L] for c, L in cyc.items()}; s.inside = dict(inside)
        s.where = {(v, c): i for c, L in s.cyc.items() for i, (v, _, _) in enumerate(L)}
        s._faces = None
        # each vertex is on exactly two circles, one of which enters the other's disc where the other leaves
        seen = {}
        for c, L in s.cyc.items():
            for v, d, e in L: seen.setdefault(v, []).append((c, d, e))
        for v, T in seen.items():
            if not (len(T) == 2 and T[0][0] == T[1][1] and T[0][1] == T[1][0] and T[0][2] != T[1][2]): raise Bad(f'vertex {v}')
        s.vertex = {v: tuple(sorted((T[0][0], T[0][1]))) for v, T in seen.items()}
        for c in s.cyc:
            for d in s.cyc:
                if c == d: continue
                E = [e for _, o, e in s.cyc[c] if o == d]
                if len(E) not in (0, 2) or sum(E) != len(E) // 2: raise Bad('crossings of a pair')
                if (not E) != ((c, d) in s.inside): raise Bad('inside')

    def crosses(s, c, d): return c != d and (c, d) not in s.inside

    def arc_side(s, c, i, d):
        """is the edge of c from its crossing i to the next one in the disc of d?"""
        if (c, d) in s.inside: return s.inside[c, d]
        L = s.cyc[c]; n = len(L)
        for k in range(n):
            _, o, e = L[(i - k) % n]
            if o == d: return e
        raise Bad('arc_side')

    def vertex_side(s, v, d):
        """is the vertex v in the disc of d (d not through v)?"""
        c = s.vertex[v][0]
        if d in s.vertex[v]: raise Bad('vertex_side')
        i = s.where[v, c]; a, b = s.arc_side(c, i, d), s.arc_side(c, (i - 1) % len(s.cyc[c]), d)
        if a != b: raise Bad('vertex_side')
        return a

    def faces(s):
        """[(sides, edges)]:  sides[c] = 1 if the face is in the disc of c;  edges = [(c, i)] the edges on its boundary (edge i = from crossing i to i + 1 of c), in order.
        A boundary is followed with the face on the left.  Along c in its own direction the face on the left is in the disc of c, against it the face is outside."""
        if s._faces is not None: return s._faces
        todo = {(c, i, d) for c, L in s.cyc.items() for i in range(len(L)) for d in (1, 0)}; out = []
        while todo:
            x = first = min(todo); E = []; vs = []
            while True:
                if x not in todo: raise Bad('boundary walk')
                todo.remove(x); c, i, fw = x; n = len(s.cyc[c]); E.append((c, i, fw))
                v, d, e = s.cyc[c][(i + 1) % n if fw else i]; vs.append(v)
                # before v we are in the disc of d iff (going forward and c leaves d there) or (going backward and c enters d there)
                ind = (1 - e) if fw else e
                j = s.where[v, d]; m = len(s.cyc[d])
                x = (d, j, 1) if ind else (d, (j - 1) % m, 0)          # the face stays on the left: forward along d iff it is in the disc of d
                if x == first: break
            c, i, fw = first; sides = tuple(fw if d == c else s.arc_side(c, i, d) for d in C6)
            for b, j, g in E:
                if any((g if d == b else s.arc_side(b, j, d)) != sides[d] for d in C6): raise Bad('sides of a face')
            out.append((sides, [(b, j) for b, j, _ in E], vs))
        V = len(s.vertex)
        if len(out) != V + 2: raise Bad('Euler')
        s._faces = out; return out

    def face(s, circles, sides):
        """the face with these circles on its boundary (once each) and these sides;  it must be unique"""
        F = [f for f in s.faces() if tuple(sorted(c for c, _ in f[1])) == tuple(circles) and f[0] == tuple(sides)]
        if len(F) != 1: raise Bad(f'face {circles} {sides}: {len(F)}')
        return F[0]

    def signvectors(s, T):
        """the set of side vectors of the circles T over all faces"""
        return {tuple(f[0][c] for c in T) for f in s.faces()}


def read_maps(path=os.path.join(HERE, 'data', 'maps.json')):
    D = json.load(open(path)); out = {}
    for i, m in D.items():
        cyc = {int(c): [tuple(t) for t in L] for c, L in m['cyc'].items()}; ins = {tuple(map(int, k.split(','))): v for k, v in m['inside'].items()}
        out[int(i)] = Arrangement(cyc, ins)
    return out


class State:
    """the state (A, key, Z, W);  Z, W = lists of (circles, sides).   points[name] = {'on': circles through it, 'side': {d: 1 if in the disc of d}, 'pos': {c: place on c}, 'kind'}
    names:  ('Z', z), ('W', w), ('V', v) for a vertex v of A that is in no face of Z and W"""
    def __init__(s, A, key, Z, W=()):
        s.A, s.key = A, key; s.Z = [(tuple(z), tuple(m)) for z, m in Z]; s.W = [(tuple(w), tuple(m)) for w, m in W]
        s.z = [z for z, _ in s.Z]; s.w = [w for w, _ in s.W]
        if len(set(s.z)) != len(s.z) or len(set(s.w)) != len(s.w): raise Bad('two faces of the same circles')
        if any(len(z) != 3 for z in s.z) or any(len(w) != 2 for w in s.w): raise Bad('Z, W')
        used = {}; s.points = {}
        for kind, L in (('Z', s.Z), ('W', s.W)):
            for t, m in L:
                f = A.face(t, m); vs = set(f[2])
                if len(vs) != len(t): raise Bad('vertices of a face')
                for v in vs:
                    if v in used: raise Bad('faces with a common vertex')
                    used[v] = (kind, t)
                for v in vs:                                                                # the other circles have one side on the whole face
                    for d in C6:
                        if d not in t and A.vertex_side(v, d) != m[d]: raise Bad('side at a face')
                pos = {}
                for c, i in f[1]: pos[c] = i + .5                                            # the edge i of c is shrunk
                s.points[kind, t] = {'on': t, 'side': {d: m[d] for d in C6 if d not in t}, 'pos': pos}
        s.of_vertex = used
        for v, (c, d) in A.vertex.items():
            if v in used: continue
            s.points['V', v] = {'on': (c, d), 'side': {e: A.vertex_side(v, e) for e in C6 if e not in (c, d)}, 'pos': {c: A.where[v, c], d: A.where[v, d]}}
        for t in s.w:
            for z in s.z:
                if set(t) <= set(z): raise Bad('a contact inside a triple point')

    def touching(s, c, d): return tuple(sorted((c, d))) in s.w

    def crossing(s, c, d): return s.A.crosses(c, d) and not s.touching(c, d)

    def ends(s, x, y):
        """the names of the points E (x enters the disc of y) and L (x leaves it), for circles that cross (also for a digon of W: both are the point of contact then)"""
        r = {}
        for v, o, e in s.A.cyc[x]:
            if o == y: r[e] = s.of_vertex.get(v, ('V', v))
        return r[1], r[0]

    def sign_at(s, p, d):
        """the sign of h_d (h_d < 0 on the disc) at the point p, 0 if d goes through p"""
        P = s.points[p]; return 0 if d in P['on'] else -1 if P['side'][d] else 1

    def second(s, x, y):
        """for x, y in exactly one z: the name of the other crossing of x and y"""
        E, L = s.ends(x, y); p = [q for q in (E, L) if q[0] == 'V']
        if len(p) != 1: raise Bad('second')
        return p[0]
