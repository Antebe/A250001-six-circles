"""orient.py -- the orientation lemma of Section 10.2 (Lemma 'orient'), my own formulation:
for a circle c and three circles x, y, z crossing c whose ends on c (run with the disc of c on the left) have the cyclic type
  A: x x y y z z  (three caps; (x, y, z) = the order of the blocks, starting from any block)
  B: x x y z y z  (a cap x and an interleaved pair; y = the circle whose end follows the cap),
put eps_u = -1 if the ends of a chord that does not cross u lie in the disc of u, else +1 (for y, z of type B: the ends of x),
and v = sign det[h_c, h_x, h_y, h_z] * eps_x eps_y eps_z.  The lemma says: v * w(type) is the same number for all such
quadruples of a drawing (w(A), w(B) are calibrated on real drawings in calibrate())."""
import itertools, sys, os
import kf


def quads(B):
    """[(type, (c, x, y, z), eps product)]"""
    out = []
    for c in range(6):
        L = B.seq[c]; lab = [d for d, _ in L]
        for T in itertools.combinations(sorted(set(lab)), 3):
            pos = [k for k, d in enumerate(lab) if d in T]
            sq = [lab[k] for k in pos]                        # cyclic word of 6 letters
            n = 6; adj = [sq[k] == sq[(k + 1) % n] for k in range(n)]
            if sum(adj) == 3:                                 # x x y y z z
                starts = [k for k in range(n) if adj[k]]
                order = [sq[k] for k in starts]               # blocks in cyclic order
                i0 = order.index(min(order)); x, y, z = order[i0:] + order[:i0]; typ = 'A'
            elif sum(adj) == 1:
                k = adj.index(True); x = sq[k]; rest = [sq[(k + 2 + t) % n] for t in range(4)]
                if not (rest[0] == rest[2] and rest[1] == rest[3] and rest[0] != rest[1]): continue
                y, z = rest[0], rest[1]; typ = 'B'
            else: continue
            # ends of the chords: positions in L
            ends = {u: [pos[k] for k in range(n) if sq[k] == u] for u in (x, y, z)}
            def side_of_end(u, w):                            # are the ends of chord w inside the disc of u?
                vals = {B.side(c, e, u) for e in ends[w]}
                assert len(vals) == 1, (c, x, y, z, u, w)
                return vals.pop()
            if typ == 'A': eps = [(-1 if side_of_end(x, y) else 1), (-1 if side_of_end(y, x) else 1), (-1 if side_of_end(z, x) else 1)]
            else: eps = [(-1 if side_of_end(x, y) else 1), (-1 if side_of_end(y, x) else 1), (-1 if side_of_end(z, x) else 1)]
            out.append((typ, (c, x, y, z), eps[0] * eps[1] * eps[2]))
    return out


W = {'A': None, 'B': None}


def value(B, key, q):
    typ, (c, x, y, z), e = q
    return kf.ksign(key, (c, x, y, z)) * e


def ok(B, key, w):
    """K4 for the key: one common value of v * w(type)"""
    vals = {value(B, key, q) * w[q[0]] for q in quads(B)}
    return len(vals) <= 1
