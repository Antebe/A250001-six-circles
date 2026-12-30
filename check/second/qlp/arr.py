"""arr.py -- my own reading of an arrangement code (written for this review, no repository code).

Code format (data/arr_6.txt): one character per byte, value = ord(ch) - 48.  Vertex v owns the darts 4v..4v+3 in counterclockwise
order; darts 4v+j and 4v+j+2 lie on the same curve (straight ahead).  The two bytes of dart d = 4v+j are (w, j') with tw[d] = 4w+j',
the dart at the other end of the edge.

Conventions fixed here (they are conventions, chosen so that the labels can be compared with the repository's data):
  * curves are numbered in the order in which a scan of the darts d = 0, 1, .. meets them;
  * the face to the left of a dart d is traced by d -> cw(tw[d]); face 0 is the face to the left of dart 0;
  * the chosen side ("disc") of a curve is the side that does NOT contain face 0.
"""

def opp(d): return (d & ~3) | ((d + 2) & 3)
def cw(d): return (d & ~3) | ((d + 3) & 3)
def ccw(d): return (d & ~3) | ((d + 1) & 3)


class Arr:
    def __init__(self, code):
        c = [ord(ch) - 48 for ch in code.strip()]
        assert len(c) % 8 == 0
        self.V = V = len(c) // 8
        self.tw = tw = [4 * c[2 * d] + c[2 * d + 1] for d in range(4 * V)]
        assert all(0 <= tw[d] < 4 * V and tw[d] != d and tw[tw[d]] == d for d in range(4 * V)), 'not an involution'
        # curves
        cid = [-1] * (4 * V); n = 0
        for d in range(4 * V):
            if cid[d] < 0:
                x = d
                while True:
                    cid[x] = n; y = tw[x]; cid[y] = n; x = opp(y)
                    if x == d: break
                n += 1
        self.cid = cid; self.n = n
        for v in range(V):
            assert cid[4 * v] == cid[4 * v + 2] and cid[4 * v + 1] == cid[4 * v + 3] and cid[4 * v] != cid[4 * v + 1]
        # faces (left of a dart)
        fid = [-1] * (4 * V); F = 0
        for d in range(4 * V):
            if fid[d] < 0:
                x = d
                while fid[x] < 0:
                    fid[x] = F; x = cw(tw[x])
                assert x == d
                F += 1
        self.fid = fid; self.F = F
        assert V - 2 * V + F == 2, 'not a sphere map'
        # sides of the faces: bit k = 1 iff the face is on the side of curve k that does not contain face 0
        side = [None] * F; side[0] = 0; todo = [0]
        darts_of = [[] for _ in range(F)]
        for d in range(4 * V): darts_of[fid[d]].append(d)
        while todo:
            f = todo.pop()
            for d in darts_of[f]:
                g = fid[tw[d]]; s = side[f] ^ (1 << cid[d])
                if side[g] is None: side[g] = s; todo.append(g)
                else: assert side[g] == s, 'inconsistent sides'
        self.side = side
        # vertices: the two curves, side vector w.r.t. the other curves (+1 inside the disc, -1 outside)
        self.vcur = [(cid[4 * v], cid[4 * v + 1]) for v in range(V)]
        self.vside = []
        for v in range(V):
            f = fid[4 * v]; a, b = self.vcur[v]
            self.vside.append({k: (1 if side[f] >> k & 1 else -1) for k in range(n) if k not in (a, b)})
        # traversal of every curve with its disc on the left: list of (vertex, other curve)
        self.seq = {}
        for k in range(n):
            d0 = min(d for d in range(4 * V) if cid[d] == k)
            vs = []; x = d0
            while True:
                vs.append(x >> 2); x = opp(tw[x])
                if x == d0: break
            if not (side[fid[d0]] >> k & 1): vs = vs[::-1]          # left of d0 not in the disc: run the other way
            self.seq[k] = [(v, self.vcur[v][1] if self.vcur[v][0] == k else self.vcur[v][0]) for v in vs]
        # pairs
        self.verts = {}
        for v, (a, b) in enumerate(self.vcur): self.verts.setdefault((min(a, b), max(a, b)), []).append(v)
        assert all(len(x) == 2 for x in self.verts.values())

    def crossing(self, i, j): return (min(i, j), max(i, j)) in self.verts

    def relabel(self, p):
        """data with circle c renamed p[c]: returns (vertex sides per pair, sequences) in the new labels"""
        pairs = {}
        for (a, b), vs in self.verts.items():
            A, B = sorted((p[a], p[b]))
            pairs[(A, B)] = [{p[k]: s for k, s in self.vside[v].items()} for v in vs]
        seq = {p[k]: [(v, p[o]) for v, o in L] for k, L in self.seq.items()}
        return pairs, seq


def load_codes(path):
    with open(path) as f: return [ln.strip() for ln in f]
