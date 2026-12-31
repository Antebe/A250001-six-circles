#!/usr/bin/env python3
"""Compares the list of the repository with the list that Felsner and Scheucher publish (made with other programs by other people).

Their file all<n>.mod2s6 (https://www3.math.tu-berlin.de/diskremath/pseudocircles/?show=pseudocircles) has one graph per line, in the format sparse6.  The nodes are the crossings, the segments and
the faces of the arrangement;  a segment is joined to its two ends and to the two faces beside it.  More nodes tell the kinds apart.  For n = 3, 4, 5 every face has a pendant node of degree 1.
For n = 6 there are three hubs with 1, 2 and 3 pendant nodes:  they are joined to all crossings, all segments and all faces.  (This was read off from the numbers of nodes and edges;  the
assertions below check it for every line.)
Why the graph determines the arrangement up to homeomorphism:  removing a crossing does not disconnect the arrangement (every circle through it stays connected and meets the other one again), so the
four faces around a crossing are different.  Hence two of the four segments at a crossing are neighbours iff they have a common face, which gives the cyclic order at every crossing up to its
direction, and a segment with the faces A, B on its sides carries the direction from one end to the other.  So the map is known up to one global reflection.
The program rebuilds each map, writes it as a code (numbering of the crossings arbitrary) and lets 'tool codes' find the canonical form, for both lists.

usage: compare_fs.py FILE.mod2s6 N ARR_N.txt WORKDIR [PROCESSES]        standard library only; prints EQUAL or DIFFERENT"""
import sys, os, subprocess
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); TOOL = os.environ.get('TOOL', os.path.join(HERE, '..', '..', 'work', 'bin', 'tool'))


def sparse6(s):
    assert s[0] == ':'; b = [ord(c) - 63 for c in s[1:].strip()]; assert all(0 <= x < 64 for x in b)
    if b[0] == 63: assert b[1] != 63; n = b[1] << 12 | b[2] << 6 | b[3]; b = b[4:]
    else: n = b[0]; b = b[1:]
    k = max(1, (n - 1).bit_length()); bits = [x >> (5 - i) & 1 for x in b for i in range(6)]; E = []; v = i = 0
    while i + 1 + k <= len(bits):
        x = 0
        for t in bits[i + 1:i + 1 + k]: x = 2 * x + t
        v += bits[i]; i += 1 + k
        if v >= n: break
        if x > v: v = x
        elif x < n: E.append((x, v))
    return n, E


def rebuild(line):
    """the map as a code: for every crossing and each of its four places (counterclockwise) the crossing and the place at the other end"""
    n, E = sparse6(line); N = [[] for _ in range(n)]
    for a, b in E: assert a != b; N[a].append(b); N[b].append(a)
    assert all(len(set(L)) == len(L) for L in N)
    pend = {p for p in range(n) if len(N[p]) == 1}; hub = {}
    for p in pend: hub.setdefault(N[p][0], []).append(p)
    if len(hub) == 3 and sorted(map(len, hub.values())) == [1, 2, 3]:                              # the format of n = 6
        kind = {len(P): set(N[h]) - pend for h, P in hub.items()}; ver, seg, face = sorted(kind[1]), kind[2], kind[3]; V = len(ver)
        assert n == 4 * V + 11 and len(E) == 12 * V + 8 and not (kind[1] & seg or kind[1] & face or seg & face or (kind[1] | seg | face) & (pend | set(hub)))
        N = [[x for x in L if x not in hub] for L in N]
    else:                                                                                          # the format of n = 3, 4, 5
        face = {N[p][0] for p in pend}; seg = {s for f in face for s in N[f]} - pend; ver = [v for v in range(n) if v not in face and v not in pend and v not in seg]; V = len(ver)
        assert len(pend) == V + 2 and n == 5 * V + 4 and len(E) == 9 * V + 2
    assert len(seg) == 2 * V and len(face) == V + 2 and all(len(N[v]) == 4 for v in ver)
    side = {}; ends = {}
    for s in seg:
        side[s] = [f for f in N[s] if f in face]; ends[s] = [v for v in N[s] if v not in face]; assert len(side[s]) == len(ends[s]) == 2 and set(ends[s]) <= set(ver)
    def around(v, s, a):
        """the segments at v in the cyclic order that starts with s and has the face a before s"""
        L = N[v]; assert len(L) == 4 and s in L; out = []; F = []
        for _ in range(4):
            out.append(s); b = side[s][0] if side[s][1] == a else side[s][1]; assert a in side[s]; F.append(a)
            t = [x for x in L if x != s and b in side[x]]; assert len(t) == 1; s, a = t[0], b
        assert s == out[0] and len(set(out)) == 4 and len(set(F)) == 4; return out, F
    v0 = ver[0]; s0 = N[v0][0]; rot = {v0: around(v0, s0, side[s0][0])}; num = {v0: 0}; order = [v0]
    for v in order:                                                # the direction is carried along the segments
        out, F = rot[v]
        for i, s in enumerate(out):
            w = ends[s][0] if ends[s][1] == v else ends[s][1]; after = F[(i + 1) % 4]      # the face after s at v is the face before s at w
            if w not in rot: rot[w] = around(w, s, after); num[w] = len(order); order.append(w)
            else: o, G = rot[w]; assert G[o.index(s)] == after      # the directions agree: the surface is orientable
    assert len(order) == V
    return ''.join(chr(48 + num[w]) + chr(48 + rot[w][0].index(s)) for v in order for s in rot[v][0] for w in [ends[s][0] if ends[s][1] == v else ends[s][1]])


if __name__ == '__main__':
    f, n, arr, wd = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; os.makedirs(wd, exist_ok=True)
    with Pool(int(sys.argv[5]) if len(sys.argv) > 5 else 4) as p, open(f'{wd}/fs_{n}.txt', 'w') as g: g.writelines(c + '\n' for c in p.imap(rebuild, open(f), 500))
    def canon(fn):
        out = f'{wd}/canon_{os.path.basename(fn)}'; subprocess.run(f'"{TOOL}" codes "{fn}" {n} > "{out}"', shell=True, check=True); L = [l.split() for l in open(out)]
        assert all(l[7] == 'ok' for l in L), 'not a connected arrangement of pseudocircles'; return [l[0] for l in L]
    A, B = canon(f'{wd}/fs_{n}.txt'), canon(arr); a, b = set(A), set(B)
    print(f'n = {n}: their list {len(A)} lines, {len(a)} different; the list of the repository {len(B)} lines, {len(b)} different; only theirs {len(a - b)}, only ours {len(b - a)}:', 'EQUAL' if a == b else 'DIFFERENT')
    sys.exit(a != b)
