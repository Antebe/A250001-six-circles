"""arr: my own combinatorics of connected arrangements of pseudocircles on the sphere, from the codes of data/arr_6.txt.
A code has 8 characters per vertex: for the darts 4v + k (k = 0..3 counterclockwise around v; k and k + 2 on one curve) the
vertex and the dart number at the other end of the edge (characters minus '0').  Written for this review; no repository code.
Conventions chosen to be comparable with the first programs (check/first/angdump.cpp), and checked against it:
  face 0 = the face to the left of dart 0; the disc of a curve is its side that does not contain face 0;
  C[k] = vertices of curve k in the order in which the disc is on the left; S[(v, k)] = 1 if v is in the disc of k."""
import itertools

opp = lambda d: (d & ~3) | ((d + 2) & 3)
cw = lambda d: (d & ~3) | ((d + 3) & 3)          # the next dart clockwise around the vertex


class Arrangement:
    def __init__(s, code):
        assert len(code) % 8 == 0
        s.V = V = len(code) // 8; s.e = e = [4 * (ord(code[2 * d]) - 48) + (ord(code[2 * d + 1]) - 48) for d in range(4 * V)]
        assert all(0 <= x < 4 * V and x != d and e[x] == d for d, x in enumerate(e)), 'not an involution'
        # curves: walk d -> opp(e[d]) (straight ahead through the vertex at the other end)
        s.cid = cid = [-1] * (4 * V); s.walks = []
        for d0 in range(4 * V):
            if cid[d0] >= 0: continue
            k = len(s.walks); w = []; d = d0
            while True:
                cid[d] = k; cid[e[d]] = k; w.append(d); d = opp(e[d])
                if d == d0: break
            s.walks.append(w)
        s.N = len(s.walks)
        for v in range(V): assert cid[4 * v] == cid[4 * v + 2] and cid[4 * v + 1] == cid[4 * v + 3] and cid[4 * v] != cid[4 * v + 1], 'not a crossing'
        # faces: the face to the left of dart d is the orbit of d under x -> cw(e[x])
        s.face = face = [-1] * (4 * V); s.faces = []
        for d0 in range(4 * V):
            if face[d0] >= 0: continue
            f = len(s.faces); L = []; d = d0
            while face[d] < 0: face[d] = f; L.append(d); d = cw(e[d])
            assert d == d0
            s.faces.append(L)
        assert V - 2 * V + len(s.faces) == 2, 'not on the sphere / not connected'
        # sides: BFS from face 0; crossing the edge of dart d changes the side of curve cid[d]
        side = [None] * len(s.faces); side[0] = 0; todo = [0]
        while todo:
            f = todo.pop()
            for d in s.faces[f]:
                g = face[e[d]]; sv = side[f] ^ (1 << cid[d])
                if side[g] is None: side[g] = sv; todo.append(g)
                else: assert side[g] == sv, 'inconsistent sides'
        s.side = side
        s.X = {v: (cid[4 * v], cid[4 * v + 1]) for v in range(V)}
        s.S = {(v, k): (side[face[4 * v]] >> k) & 1 for v in range(V) for k in range(s.N) if k not in s.X[v]}
        # C[k]: vertices along curve k with the disc on the left (left face of the dart has bit k set)
        s.C = {}; s.dartC = {}
        for k, w in enumerate(s.walks):
            if (side[face[w[0]]] >> k) & 1: ds = w
            else: ds = [e[d] for d in reversed(w)]          # the walk in the other direction
            s.C[k] = [d >> 2 for d in ds]; s.dartC[k] = ds      # ds[i] leaves C[k][i] towards C[k][i + 1]; the disc of k is on its left

    def cxs(s): return {'N': s.N, 'V': s.V, 'C': s.C, 'X': s.X, 'S': s.S}


def read_codes(fn, ids):
    ids = set(ids); out = {}
    with open(fn) as f:
        for n, line in enumerate(f):
            if n in ids: out[n] = line.strip()
    return out


def angdump(ids, n=6, work=None):
    """the data of the first programs for comparison (runs angdump4 in check/work; nothing is written)"""
    import os, subprocess
    work = work or os.path.abspath(__file__).rsplit('/check/second/', 1)[0] + '/check/work'
    out = subprocess.run(['./angdump4', str(n)], input=''.join(f'{i}\n' for i in ids), capture_output=True, text=True, cwd=work).stdout
    res = {}; cur = None
    for ln in out.splitlines():
        p = ln.split()
        if not p: continue
        if p[0] == 'A': cur = {'id': int(p[1]), 'N': int(p[2]), 'V': int(p[3]), 'C': {}, 'X': {}, 'S': {}}
        elif p[0] == 'C': cur['C'][int(p[1])] = [int(x) for x in p[2:]]
        elif p[0] == 'X': cur['X'][int(p[1])] = (int(p[2]), int(p[3]))
        elif p[0] == 'S': cur['S'][(int(p[1]), int(p[2]))] = int(p[3])
        elif p[0] == 'E': res[cur['id']] = cur
    return res


def same_cyclic(a, b):
    n = len(a)
    return n == len(b) and any(a[i:] + a[:i] == b for i in range(n))


def compare(A, B):
    """the data A of this file against B of the first programs (dicts with N, V, C, X, S); returns a list of differences"""
    out = []
    if A['N'] != B['N'] or A['V'] != B['V']: out.append('size')
    for k in A['C']:
        if not same_cyclic(A['C'][k], B['C'][k]): out.append(f'C {k}')
    for v in A['X']:
        if tuple(A['X'][v]) != tuple(B['X'][v]): out.append(f'X {v}')
    if A['S'] != B['S']: out.append('S')
    return out


if __name__ == '__main__':
    import os, sys
    ids = [int(x.split()[1] if len(x.split()) > 1 else x) for x in sys.stdin if x.strip()]
    codes = read_codes(os.path.abspath(__file__).rsplit('/check/second/', 1)[0] + '/check/work/data/arr_6.txt', ids)
    B = angdump(ids); bad = 0
    for i in ids:
        d = compare(Arrangement(codes[i]).cxs(), B[i])
        if d: bad += 1; print(i, 'DIFF', d)
    print(len(ids), 'compared,', bad, 'with differences')
