"""colevents: the combinatorial part of the collapse method (paper section 13), written for this review from the paper, with its own
dart-based faces (arr.py).  For a circle c and a side s (1 = disc of c, 0 = the other side, the repository's convention):
  admissible(c, s): c crosses at least three circles, no digon face on side s has an edge on c, no circle that misses c lies on side s;
  triangles(c, s): triangle faces on side s with one edge on c: (circles, base edge index on c, apex vertex, vertices, edges);
  pairs: pairs of these with different apexes;
  events(T1, T2): for both directions of step 3 the possible first events, derived as follows.  After steps 1 and 2 the
  arrangement is T with the edges of T1 and T2 contracted to points P1, P2.  Turning c about P1, P2, the arc A (edges of c after
  the base of T1 and before the base of T2, in the order of C[c]) moves into side s and the other arc B into 1 - s, or the reverse.
    tri T     a face that is a triangle with an edge on a moving arc, on the side into which it moves, and has no vertex of T1, T2
              (a face with the fixed point P1 or P2 cannot shrink to a point)
    tan T y   the face on that side of an arc edge with an end at P_i is, after the contraction, a digon P_i Z bounded by c and y
    dig y     a digon of T with an edge on a moving arc, no vertex of T1, T2
    out y     a circle that misses c on the side into which an arc moves
    eq y      y passes through P1 and P2 and the region swept until c reaches y contains no vertex of two other circles"""
import itertools
from arr import opp


class Col:
    def __init__(s, AR):
        s.AR = AR; s.e = AR.e; s.cid = AR.cid; s.face = AR.face; s.faces = AR.faces; s.side = AR.side; s.N = AR.N
        s.C, s.X, s.S = AR.C, AR.X, AR.S
        s.edge_of = {}                                   # unordered edge {d, e[d]} -> (curve, index on the curve's C list)
        for k, ds in AR.dartC.items():
            for i, d in enumerate(ds): s.edge_of[frozenset((d, s.e[d]))] = (k, i)

    def fdarts(s, f): return s.faces[f]

    def fverts(s, f): return {d >> 2 for d in s.faces[f]}

    def fedges(s, f): return [s.edge_of[frozenset((d, s.e[d]))] for d in s.faces[f]]

    def side_face(s, c, i, sd):
        """the face on side sd of the edge i of c (sd = 1: the disc of c, on the left of the dart dartC[c][i])"""
        d = s.AR.dartC[c][i]; return s.face[d] if sd == 1 else s.face[s.e[d]]

    def neighbours(s, c): return {o for v, p in s.X.items() if c in p for o in p if o != c}

    def admissible(s, c, sd):
        nb = s.neighbours(c)
        if len(nb) < 3: return 'c crosses fewer than three circles'
        for i in range(len(s.C[c])):
            f = s.side_face(c, i, sd)
            if len(s.faces[f]) == 2: return 'a digon at c on this side'
        for y in range(s.N):
            if y != c and y not in nb and any(s.S[(v, c)] == sd for v, p in s.X.items() if y in p): return 'a circle that misses c lies on this side'
        return None

    def triangles(s, c, sd):
        out = []
        for i in range(len(s.C[c])):
            f = s.side_face(c, i, sd); E = s.fedges(f)
            if len(E) == 3 and len({k for k, _ in E}) == 3 and sum(k == c for k, _ in E) == 1:
                vs = s.fverts(f); base = {s.C[c][i], s.C[c][(i + 1) % len(s.C[c])]}; apex, = vs - base
                out.append({'circles': tuple(sorted(k for k, _ in E)), 'base': i, 'apex': apex, 'verts': vs, 'edges': set(E), 'face': f})
        return out

    def pairs(s, c, sd):
        T = s.triangles(c, sd)
        return [(a, b) for a, b in itertools.combinations(T, 2) if a['apex'] != b['apex']]

    def events(s, c, sd, T1, T2):
        """[events of the direction in which the arc after T1 (in the order of C[c]) moves into sd, events of the other direction]"""
        n = len(s.C[c]); i1, i2 = T1['base'], T2['base']
        A = [(i1 + k) % n for k in range(1, (i2 - i1) % n)]; B = [(i2 + k) % n for k in range(1, (i1 - i2) % n)]
        gone = T1['edges'] | T2['edges']; V1, V2 = T1['verts'], T2['verts']
        def contracted(f):
            """the boundary of face f after the contraction: remaining edges and the vertices, with P1, P2 for the vertices of T1, T2"""
            E = [x for x in s.fedges(f) if x not in gone]
            vs = {('P1' if v in V1 else 'P2' if v in V2 else v) for v in s.fverts(f)}
            return E, vs
        def moves(arc, side_):
            ev = set()
            for i in arc:
                f = s.side_face(c, i, side_); E, vs = contracted(f); full = s.fedges(f)
                inc = bool(s.fverts(f) & (V1 | V2))
                if len(full) == 3 and not inc and not (set(full) & gone): ev.add(('tri', tuple(sorted(k for k, _ in full))))
                if len(full) == 2 and not inc: ev.add(('dig', next(k for k, _ in full if k != c)))
                if inc and len(E) == 2:
                    other = [x for x in E if x != (c, i)]
                    if len(other) == 1:
                        y = other[0][0]; ps = {v for v in vs if v in ('P1', 'P2')}
                        if len(ps) == 1:
                            P = ps.pop(); T = T1 if P == 'P1' else T2; ev.add(('tan', T['circles'], y))
                        # a digon with the vertices P1 and P2: c turns into y ('eq', below)
            nb = s.neighbours(c)
            for y in range(s.N):
                if y != c and y not in nb and any(s.S[(v, c)] == side_ for v, p in s.X.items() if y in p): ev.add(('out', y))
            return ev
        def eq(arc):
            ev = set()
            for y in (set(T1['circles']) & set(T2['circles'])) - {c}:
                f = s.side_face(c, arc[0], 1); t = (s.side[f] >> y) & 1          # the side of y on which the arc lies
                swept = [v for v, p in s.X.items() if c not in p and y not in p and ((s.S[(v, c)] == sd) == (s.S[(v, y)] == t))]
                if not swept: ev.add(('eq', y))
            return ev
        return [sorted(moves(A, sd) | moves(B, 1 - sd) | eq(A)), sorted(moves(B, sd) | moves(A, 1 - sd) | eq(B))]
