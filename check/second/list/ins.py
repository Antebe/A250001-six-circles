# Independent implementation of the insertion search of chapter 3 (written for the workbook, not the project's code).
# Maps: darts 4v+p, p = place 0..3 counterclockwise; e[d] = other end of the arc.
import sys
from collections import Counter, defaultdict

def parse(code):
    V = len(code) // 8
    e = []
    for i in range(4 * V):
        v = ord(code[2 * i]) - 48
        p = ord(code[2 * i + 1]) - 48
        e.append(4 * v + p)
    for d in range(4 * V):
        assert e[e[d]] == d and e[d] != d
    return e

def cw(d):   # next dart clockwise at the same crossing: place - 1
    return (d & ~3) | ((d + 3) & 3)

def opp(d):
    return (d & ~3) | ((d + 2) & 3)

def faces(e):
    """face[d] = index of the face on the left of dart d; cycles = list of dart cycles (phi)."""
    n = len(e)
    face = [-1] * n
    cycles = []
    for d in range(n):
        if face[d] < 0:
            cyc = []
            x = d
            while face[x] < 0:
                face[x] = len(cycles)
                cyc.append(x)
                x = cw(e[x])
            assert x == d
            cycles.append(cyc)
    return face, cycles

def curves(e):
    n = len(e)
    cid = [-1] * n
    c = 0
    for d in range(n):
        if cid[d] < 0:
            x = d
            while cid[x] < 0:
                cid[x] = c
                t = e[x]
                cid[t] = c
                x = opp(t)
            c += 1
    return cid, c

def canon_all_flags(e):
    """smallest breadth-first word over all 8V flags (FACTS section 3); returns (word as string, number of flags that give it)"""
    V = len(e) // 4
    best = None
    cnt = 0
    for s in range(4 * V):
        for o in (1, -1):
            label = [-1] * V
            ref = [0] * V
            order = [s >> 2]
            label[s >> 2] = 0
            ref[s >> 2] = s & 3
            word = []
            qi = 0
            while qi < len(order):
                v = order[qi]
                qi += 1
                for j in range(4):
                    d = 4 * v + ((ref[v] + o * j) % 4)
                    t = e[d]
                    w = t >> 2
                    if label[w] < 0:
                        label[w] = len(order)
                        ref[w] = t & 3
                        order.append(w)
                    jj = (((t & 3) - ref[w]) * o) % 4
                    word.append(label[w])
                    word.append(jj)
            assert len(order) == V
            word = tuple(word)
            if best is None or word < best:
                best = word
                cnt = 1
            elif word == best:
                cnt += 1
    return ''.join(chr(48 + x) for x in best), cnt

class Insert:
    """Algorithm INSERT as stated in the text."""
    def __init__(self, e):
        self.e = e
        self.nd = len(e)
        self.V = self.nd // 4
        self.face, self.cycles = faces(e)
        self.cid, self.nc = curves(e)
        # arcs numbered in the order of their smaller darts
        self.arc_of = [-1] * self.nd
        self.small = []
        for d in range(self.nd):
            if d < e[d]:
                self.arc_of[d] = self.arc_of[e[d]] = len(self.small)
                self.small.append(d)
        self.E = len(self.small)
        self.pos = [0] * self.nd
        for cyc in self.cycles:
            for i, d in enumerate(cyc):
                self.pos[d] = i
        self.calls = 0
        self.out = []

    def key(self, pt, f):
        a, rank = pt
        d = self.small[a]
        if self.face[d] == f:
            return 4 * self.pos[d] + rank
        assert self.face[self.e[d]] == f
        return 4 * self.pos[self.e[d]] + (4 - rank)

    @staticmethod
    def between(a, b, x):
        if a < b:
            return a < x < b
        return x > a or x < b

    def chord_ok(self, f, a, b):
        for (c, d) in self.chords[f]:
            if self.between(a, b, c) != self.between(a, b, d):
                return False
        return True

    def run(self):
        e = self.e
        for s in range(self.E):
            d = self.small[s]
            self.s = s
            self.f0 = self.face[d]
            self.pts = [(s, 2)]
            self.dirs = [True]            # True: crosses from the left face of the smaller dart to the other side
            self.acnt = [0] * self.E
            self.ccnt = [0] * self.nc
            self.acnt[s] = 1
            self.ccnt[self.cid[d]] = 1
            self.chords = defaultdict(list)
            self.extend(self.face[e[d]])
        return self.out

    def extend(self, f):
        self.calls += 1
        e = self.e
        j = len(self.pts)
        a = self.key(self.pts[-1], f)
        if f == self.f0 and j >= 2:
            b = self.key(self.pts[0], f)
            if self.chord_ok(f, a, b):
                assert all(c % 2 == 0 for c in self.ccnt)
                self.out.append((list(self.pts), list(self.dirs)))
        for x in self.cycles[f]:
            arc = self.arc_of[x]
            c = self.cid[x]
            if arc >= self.s and self.ccnt[c] < 2:
                assert self.acnt[arc] < 2
                d = self.small[arc]
                ltor = (self.face[d] == f)
                g = self.face[e[d]] if ltor else self.face[d]
                assert g != f
                for rank in ([2] if self.acnt[arc] == 0 else [1, 3]):
                    q = (arc, rank)
                    b = self.key(q, f)
                    if self.chord_ok(f, a, b):
                        self.pts.append(q); self.dirs.append(ltor)
                        self.acnt[arc] += 1; self.ccnt[c] += 1
                        self.chords[f].append((a, b))
                        self.extend(g)
                        self.chords[f].pop()
                        self.acnt[arc] -= 1; self.ccnt[c] -= 1
                        self.pts.pop(); self.dirs.pop()

    def build(self, walk):
        """child map: new crossing V+i for the i-th point (i from 0); place 0 looks to the larger dart end of the arc,
        place 2 to the smaller, place 1 into the face on the left of the smaller dart, place 3 into the face on its right."""
        pts, dirs = walk
        m = len(pts)
        V = self.V
        e2 = list(self.e) + [-1] * (4 * m)
        onarc = defaultdict(list)
        for i, (a, rank) in enumerate(pts):
            onarc[a].append(i)
        for a, L in onarc.items():
            L.sort(key=lambda i: pts[i][1])
            d = self.small[a]
            t = self.e[d]
            prev = d
            for i in L:
                x = 4 * (V + i)
                e2[prev] = x + 2; e2[x + 2] = prev
                prev = x
            e2[prev] = t; e2[t] = prev
        for i in range(m):
            j = (i + 1) % m
            leave = 4 * (V + i) + (3 if dirs[i] else 1)     # looks into the face after point i
            arrive = 4 * (V + j) + (1 if dirs[j] else 3)    # looks into the face before point j
            e2[leave] = arrive; e2[arrive] = leave
        for d in range(len(e2)):
            assert e2[d] >= 0 and e2[e2[d]] == d and e2[d] != d
        return e2

def check_arrangement(e, n):
    """valid connected arrangement of n pseudocircles on the sphere?"""
    V = len(e) // 4
    cid, nc = curves(e)
    if nc != n:
        return False
    cnt = Counter()
    for v in range(V):
        a, b = cid[4 * v], cid[4 * v + 1]
        if a == b:
            return False
        assert cid[4 * v + 2] == a and cid[4 * v + 3] == b
        cnt[(min(a, b), max(a, b))] += 1
    if any(c != 2 for c in cnt.values()):
        return False
    face, cyc = faces(e)
    if V - 2 * V + len(cyc) != 2:
        return False
    # connected: crossing graph of curves
    adj = defaultdict(set)
    for (a, b) in cnt:
        adj[a].add(b); adj[b].add(a)
    seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y); st.append(y)
    return len(seen) == n

def code_str(e):
    return ''.join(chr(48 + (x >> 2)) + chr(48 + (x & 3)) for x in e)

if __name__ == '__main__':
    import os; DATA = os.path.abspath(__file__).rsplit('/check/second/', 1)[0] + '/check/work/data/'
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    parents = open(DATA + 'arr_%d.txt' % (n - 1)).read().split()
    target = open(DATA + 'arr_%d.txt' % n).read().split()
    allc = Counter()
    total_calls = 0
    total_walks = 0
    for pc in parents:
        I = Insert(parse(pc))
        walks = I.run()
        total_calls += I.calls
        total_walks += len(walks)
        for w in walks:
            child = I.build(w)
            assert check_arrangement(child, n), 'invalid child'
            c, aut = canon_all_flags(child)
            allc[c] += 1
        if n == 3:
            fsz = [len(c) for c in I.cycles]
            print('parent', pc, 'V', I.V, 'E', I.E, 'faces', fsz, 'calls', I.calls, 'walks', len(walks))
    print('n =', n, 'parents', len(parents), 'calls', total_calls, 'walks', total_walks, 'distinct', len(allc))
    if n == 3:
        for c in sorted(allc):
            print(c, allc[c], 'index in arr_3:', target.index(c) if c in target else None)
        print('equal to arr_3 as sets:', sorted(allc) == sorted(target))
