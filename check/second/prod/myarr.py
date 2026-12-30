"""myarr: arrangement data from the code of a connected arrangement of pseudocircles (own implementation, written from the
conventions of the map format: vertex v has darts 4v..4v+3 counterclockwise, darts k and k+2 lie on one curve, tw[d] = other end).
Gives: curve of each dart (numbered in the order of the first dart, as the repository does), the faces (face to the left of d is
traced by d -> cw(tw[d])), the side of every face w.r.t. every curve, with the 'disc' of a curve = its side that does NOT contain
the face of dart 0, the side vectors of the vertices, and the cyclic order of the vertices on each curve with the disc on the left."""
import itertools

def cw(d): return (d & ~3) | ((d + 3) & 3)
def opp(d): return (d & ~3) | ((d + 2) & 3)

def parse(code):
    s = code.strip(); assert len(s) % 8 == 0
    V = len(s) // 8; tw = [4 * (ord(s[2 * d]) - 48) + (ord(s[2 * d + 1]) - 48) for d in range(4 * V)]
    assert all(tw[tw[d]] == d and tw[d] != d for d in range(4 * V))
    return V, tw

class Arr:
    def __init__(self, code):
        V, tw = parse(code); self.V = V; self.tw = tw; D = 4 * V
        cid = [-1] * D; n = 0
        for d in range(D):
            if cid[d] < 0:
                x = d
                while True:
                    cid[x] = n; t = tw[x]; cid[t] = n; x = opp(t)
                    if x == d: break
                n += 1
        self.cid = cid; self.N = n
        fd = [-1] * D; F = 0
        for d in range(D):
            if fd[d] < 0:
                x = d
                while True:
                    fd[x] = F; x = cw(tw[x])
                    if x == d: break
                F += 1
        self.fd = fd; self.F = F
        # sides of the faces: crossing the edge of dart d (from the face left of d to the face left of tw[d]) changes the side of curve cid[d]
        side = [None] * F; side[fd[0]] = 0; todo = [fd[0]]
        fdarts = [[] for _ in range(F)]
        for d in range(D): fdarts[fd[d]].append(d)
        while todo:
            f = todo.pop()
            for d in fdarts[f]:
                g = fd[tw[d]]; sv = side[f] ^ (1 << cid[d])
                if side[g] is None: side[g] = sv; todo.append(g)
                else: assert side[g] == sv, 'inconsistent sides'
        self.side = side                                    # bit k = 1: the face lies in the disc of curve k
        self.X = {v: (cid[4 * v], cid[4 * v + 1]) for v in range(V)}
        for v in range(V): assert cid[4 * v + 2] == cid[4 * v] and cid[4 * v + 3] == cid[4 * v + 1] and cid[4 * v] != cid[4 * v + 1]
        # side of vertex v w.r.t. curve k (k not through v): +1 in the disc, -1 outside (all four faces at v agree)
        self.S = {}
        for v in range(V):
            a, b = self.X[v]
            for k in range(n):
                if k in (a, b): continue
                vals = {(side[fd[4 * v + t]] >> k) & 1 for t in range(4)}; assert len(vals) == 1
                self.S[(v, k)] = 1 if vals.pop() else -1
        # cyclic order of the vertices on each curve, walking with the disc on the left
        self.C = {}
        for k in range(n):
            d0 = min(d for d in range(D) if cid[d] == k); vs = []; d = d0
            while True:
                vs.append(d >> 2); d = opp(tw[d])
                if d == d0: break
            left_in = (side[fd[d0]] >> k) & 1
            self.C[k] = vs if left_in else vs[::-1]
        self.pairs = {}
        for v, (a, b) in self.X.items(): self.pairs.setdefault(tuple(sorted((a, b))), []).append(v)
        assert all(len(vs) == 2 for vs in self.pairs.values())
        self.cross = set(self.pairs); self.non = {p for p in itertools.combinations(range(n), 2) if p not in self.cross}

    def relabel(self, p):
        """the same arrangement with old curve c named p[c]: returns dicts X, S, C, pairs (vertex numbers unchanged)"""
        X = {v: (p[a], p[b]) for v, (a, b) in self.X.items()}; S = {(v, p[k]): s for (v, k), s in self.S.items()}
        C = {p[k]: L for k, L in self.C.items()}
        pairs = {}
        for v, (a, b) in X.items(): pairs.setdefault(tuple(sorted((a, b))), []).append(v)
        return X, S, C, pairs

def load_codes(path):
    with open(path) as f: return [ln.strip() for ln in f if ln.strip()]
