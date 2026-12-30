"""arr.py -- my own combinatorics of a connected arrangement of pseudocircles, read from its code.

Code (paper, appendix A): vertex v owns the darts 4v..4v+3 in counterclockwise order; darts 4v+j and 4v+j^2 lie on
one curve; the code lists for every dart d (in the order of d) two characters: the vertex at the other end of the edge
and the place of the twin dart there (character - '0').

Conventions that the certificates of the class "lorentz" use (they fix the labels of the vectors; they are NOT facts):
  * curve numbers: curves are numbered in the order of their smallest dart;
  * element e < N is the circle vector c_e, element N+v the null vector p_v of vertex v;
  * the disc D_k of curve k is the side of k that does NOT contain the face to the left of dart 0;
  * 'left' is defined by the counterclockwise order of the darts in the code: the face to the left of dart d is
    the one between d and the next dart counterclockwise at its vertex; walking along the face boundary with the
    face on the left, after the edge of d one turns to the dart cw(twin(d)).
Everything below is derived from the code alone.
"""


def parse_code(s):
    s = s.strip()
    if len(s) == 0 or len(s) % 8:
        raise ValueError('bad code length')
    V = len(s) // 8
    tw = []
    for d in range(4 * V):
        w = ord(s[2 * d]) - 48
        j = ord(s[2 * d + 1]) - 48
        if not (0 <= w < V and 0 <= j < 4):
            raise ValueError('bad character')
        tw.append(4 * w + j)
    for d in range(4 * V):
        if tw[d] == d or tw[tw[d]] != d:
            raise ValueError('twin map is not a fixed-point-free involution')
    return V, tw


def ccw(d): return (d & ~3) | ((d + 1) & 3)
def cw(d): return (d & ~3) | ((d + 3) & 3)
def straight(d): return d ^ 2          # the dart at the same vertex that continues the same curve


class Arr:
    def __init__(self, code):
        V, tw = parse_code(code)
        self.V, self.tw = V, tw
        D = 4 * V
        # curves, numbered by their smallest dart
        cid = [-1] * D
        n = 0
        for d in range(D):
            if cid[d] >= 0:
                continue
            x = d
            while True:
                if cid[x] >= 0 and cid[x] != n:
                    raise ValueError('curve walk meets another curve')
                cid[x] = n
                t = tw[x]
                cid[t] = n
                x = straight(t)
                if x == d:
                    break
            n += 1
        self.N, self.cid = n, cid
        for v in range(V):
            a, b = cid[4 * v], cid[4 * v + 1]
            if cid[4 * v + 2] != a or cid[4 * v + 3] != b or a == b:
                raise ValueError('not a crossing of two curves')
        # faces: face to the left of a dart, numbered by smallest dart; face 0 = left of dart 0
        fid = [-1] * D
        faces = []
        for d in range(D):
            if fid[d] >= 0:
                continue
            f = len(faces)
            cyc = []
            x = d
            while True:
                fid[x] = f
                cyc.append(x)
                x = cw(tw[x])
                if x == d:
                    break
            faces.append(cyc)
        self.fid, self.faces = fid, faces
        F = len(faces)
        if V - 2 * V + F != 2:
            raise ValueError('Euler characteristic is not 2')
        # pairs of curves and their vertices
        self.pair_vertices = {}
        for v in range(V):
            a, b = sorted((cid[4 * v], cid[4 * v + 1]))
            self.pair_vertices.setdefault((a, b), []).append(v)
        for p, vs in self.pair_vertices.items():
            if len(vs) != 2:
                raise ValueError('two curves do not cross exactly twice')
        self.crossing = set(self.pair_vertices)
        self.on = {v: (cid[4 * v], cid[4 * v + 1]) for v in range(V)}
        # sides: bit k of side[f] = 1 iff face f lies on the other side of curve k than face 0
        side = [None] * F
        side[0] = 0
        stack = [0]
        while stack:
            f = stack.pop()
            for d in faces[f]:
                g = fid[tw[d]]                       # the face across the edge of d
                s = side[f] ^ (1 << cid[d])
                if side[g] is None:
                    side[g] = s
                    stack.append(g)
                elif side[g] != s:
                    raise ValueError('inconsistent sides')
        self.side = side
        self.masks = set(side)
        # side of a vertex with respect to a curve not through it: all four faces at v must agree
        self.vin = {}
        for v in range(V):
            for k in range(n):
                if k in self.on[v]:
                    continue
                bits = {(side[fid[4 * v + j]] >> k) & 1 for j in range(4)}
                if len(bits) != 1:
                    raise ValueError('faces at a vertex on different sides of a third curve')
                self.vin[(v, k)] = bits.pop()     # 1: v inside D_k
        # positive direction of curve k: D_k on the left; cyclic order of its vertices in that direction
        self.order = {}
        self.posdart = {}          # (v, k): dart at v on curve k pointing in the positive direction of k
        for k in range(n):
            d0 = min(d for d in range(D) if cid[d] == k)
            # the face to the left of d0 is adjacent to the edge of d0, which lies on k
            fwd = (side[fid[d0]] >> k) & 1 == 1
            d = d0 if fwd else straight(d0)
            seq = []
            x = d
            while True:
                v = x >> 2
                seq.append(v)
                self.posdart[(v, k)] = x
                x = straight(tw[x])
                if x == d:
                    break
            self.order[k] = seq
            # check: the left face of every positive dart of k is inside D_k
            for v in seq:
                if (side[fid[self.posdart[(v, k)]]] >> k) & 1 != 1:
                    raise ValueError('disc not on the left along a curve')
        # at a vertex v of curves i, j: does i (positive direction) enter D_j there?
        self.enters = {}
        for v in range(V):
            i, j = self.on[v]
            for (p, q) in ((i, j), (j, i)):
                x = self.posdart[(v, p)]
                left = side[fid[x]]
                right = side[fid[tw[x]]]
                if ((left >> q) & 1) != ((right >> q) & 1):
                    raise ValueError('edge on two curves')
                self.enters[(v, p)] = (left >> q) & 1     # 1: the edge after v (on p) is inside D_q
            if self.enters[(v, i)] == self.enters[(v, j)]:
                raise ValueError('both or neither curve enters the other at a crossing')

    def nested(self, e, f):
        """for two curves that do not cross: True iff one disc contains the other (both (1,1) and (0,0) occur)"""
        q = {((m >> e) & 1, (m >> f) & 1) for m in self.masks}
        if len(q) != 3:
            raise ValueError('non-crossing curves with %d side combinations' % len(q))
        return (1, 1) in q and (0, 0) in q

    def cyc(self, k, a, b, d):
        """+1 if a, b, d follow each other in the positive cyclic order of curve k, -1 otherwise"""
        s = self.order[k]
        L = len(s)
        ia, ib, id_ = s.index(a), s.index(b), s.index(d)
        return 1 if (ib - ia) % L < (id_ - ia) % L else -1


def load_codes(path):
    with open(path) as f:
        return [l.strip() for l in f if l.strip()]
