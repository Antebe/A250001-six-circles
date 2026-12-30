"""Tables of regions from the codes of arrangements.  A program in Python of its own (nothing is imported from the
repository or from independent-check), but written after amap.h and ops.h of independent-check: the functions
parse_code, curves, faces, analyse follow those files, and rows follows ineq.cpp.  So an agreement with those programs
shows that the port is faithful, not that the method is right; for the method see the tests against drawings (test_b.py)
and the referee's program with another method (scratch/review/mytable.py).

Code of an arrangement with V crossings: 8 V characters, two per dart; dart d = 4 v + k (k = 0..3 counterclockwise at
crossing v, the darts k and k + 2 lie on one curve); the two characters of dart d give the dart at the other end of its
edge: chr(48 + v'), chr(48 + k').

Curves are numbered in the order of their first darts.  Faces: the face on the left of a dart.  Side of a face with respect
to curve c: 0 for the face of dart 0, and it changes whenever an edge of c is crossed.  The table is the set of the side
vectors of all faces, each written as a number (bit c = side of curve c).  Which side is called "inside" is arbitrary:
here inside means "not on the side of the face of dart 0"."""
import sys


def parse_code(s):
    L = len(s)
    if L == 0 or L % 8: raise ValueError('length of code')
    V = L // 8; e = [0] * (4 * V)
    for d in range(4 * V):
        v = ord(s[2 * d]) - 48; k = ord(s[2 * d + 1]) - 48
        if not (0 <= v < V and 0 <= k <= 3): raise ValueError('bad dart')
        e[d] = 4 * v + k
    for d in range(4 * V):
        if e[d] == d or e[e[d]] != d: raise ValueError('not an involution')
    return e


def curves(e):
    """cid[d] = number of the curve of dart d; returns (n, cid)"""
    cid = [-1] * len(e); n = 0
    for d in range(len(e)):
        if cid[d] < 0:
            x = d
            while True:
                y = e[x]; cid[x] = n; cid[y] = n; x = y ^ 2
                if x == d: break
            n += 1
    return n, cid


def faces(e):
    """fid[d] = face on the left of dart d; returns (F, fid, list of the darts of each face)"""
    fid = [-1] * len(e); F = 0; fd = []
    for d in range(len(e)):
        if fid[d] < 0:
            x = d; darts = []
            while True:
                fid[x] = F; darts.append(x)
                y = e[x]; x = (y & ~3) | ((y + 3) & 3)
                if x == d: break
            fd.append(darts); F += 1
    return F, fid, fd


def analyse(e):
    """returns n, the side vector of every face, the list of the darts of every face, cid"""
    n, cid = curves(e); F, fid, fd = faces(e)
    V = len(e) // 4
    for v in range(V):
        if cid[4 * v] != cid[4 * v + 2] or cid[4 * v + 1] != cid[4 * v + 3] or cid[4 * v] == cid[4 * v + 1]:
            raise ValueError('curves at a crossing')
    if V - 2 * V + F != 2: raise ValueError('not on the sphere')
    side = [-1] * F; side[0] = 0; st = [0]
    while st:
        f = st.pop()
        for x in fd[f]:
            g = fid[e[x]]; s = side[f] ^ (1 << cid[x])
            if side[g] < 0: side[g] = s; st.append(g)
            elif side[g] != s: raise ValueError('sides inconsistent')
    if min(side) < 0: raise ValueError('not connected')
    return n, side, fd, cid


def table(code):
    """n and the sorted list of the names of the regions"""
    n, side, _, _ = analyse(parse_code(code))
    return n, sorted(set(side))


# ---- what the table says about pairs and triples (this is what the Lean checker computes, too) ----

def occ(T, idx, bits):
    """some region has the sides bits[t] of the circles idx[t]"""
    return any(all(((s >> i) & 1) == b for i, b in zip(idx, bits)) for s in T)


def cross(T, i, j):
    return all(occ(T, (i, j), (a, b)) for a in (0, 1) for b in (0, 1))


def mask3(T, i, j, k):
    m = 0
    for s in T: m |= 1 << (((s >> i) & 1) | (((s >> j) & 1) << 1) | (((s >> k) & 1) << 2))
    return m


def rows(n, T):
    """the crossing pairs and the rows for the triples, in the order and with the text of ineq.cpp (mode codes).
    Each row: (text, kind, (i, j, k), (a, b, c)) where a, b, c are the sides (1 = inside) of the combination:
    for N the missing one, for K the one whose angle sum is > 1."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if cross(T, i, j)]
    ps = set(pairs); out = []
    def term(i, j, si, sj, sign, cst):
        if si == sj: return ' %d %d %d' % (i, j, sign), cst
        return ' %d %d %d' % (i, j, -sign), cst + sign
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if (i, j) in ps and (i, k) in ps and (j, k) in ps:
                    m = mask3(T, i, j, k)
                    if m == 255:
                        for s in range(8):
                            a, b, c = s & 1, (s >> 1) & 1, (s >> 2) & 1; cst = -1; t = ''
                            for (x, y, sx, sy) in ((i, j, a, b), (i, k, a, c), (j, k, b, c)):
                                tt, cst = term(x, y, sx, sy, 1, cst); t += tt
                            out.append(('K %d%s' % (cst, t), 'K', (i, j, k), (a, b, c)))
                    else:
                        miss = [s for s in range(8) if not (m >> s) & 1]
                        if len(miss) != 1: raise ValueError('triple with %d combinations' % (8 - len(miss)))
                        ms = miss[0]; s = 7 - ms
                        a, b, c = s & 1, (s >> 1) & 1, (s >> 2) & 1; cst = 1; t = ''
                        for (x, y, sx, sy) in ((i, j, a, b), (i, k, a, c), (j, k, b, c)):
                            tt, cst = term(x, y, sx, sy, -1, cst); t += tt
                        out.append(('N %d%s' % (cst, t), 'N', (i, j, k), (ms & 1, (ms >> 1) & 1, (ms >> 2) & 1)))
    return pairs, out


if __name__ == '__main__':
    # usage: tables.py codes.txt [index file]  ->  lines "index n code code ..."
    L = [l.strip() for l in open(sys.argv[1]) if l.strip()]
    todo = [int(l) for l in open(sys.argv[2]) if l.strip()] if len(sys.argv) > 2 else range(len(L))
    for i in todo:
        n, T = table(L[i])
        print(i, n, *T)
