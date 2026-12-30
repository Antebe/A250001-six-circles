"""myframe: the projective frame of Section 10, the cases and the valid constraints of a case, written independently from the
paper (exact integer arithmetic at a sample point of the chamber; the combinatorial data are functions of the signs of the 4x4
minors, which are constant on the open chamber).

Conventions that a certificate refers to (they are part of the certificate format, so they are fixed, not chosen here):
  planes 0..3 = coordinate forms, plane 4 = (1,1,1,1), plane 5 = H5 with H5[sym-1] = value(sym) - value(0), the symbols 0..4 listed
  by 'order' in increasing value, consecutive differences = the gaps g_0..g_3 > 0;
  triple point X_t (t = sorted triple of planes) = cofactor vector, x_l = (-1)^l det(the 3x3 minor without column l);
  Q(x, y) = sum_{a<b} q_ab (x_a y_b + x_b y_a) + sum_a q_aa x_a y_a.
A row (s, a, b) means s Q(X_a, X_b) > 0 at every drawing of the case."""
import itertools
from fractions import Fraction

def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

def det4(m):
    return sum((-1) ** c * m[0][c] * det3([[r[k] for k in range(4) if k != c] for r in m[1:]]) for c in range(4) if m[0][c])

def cof(rows):
    return [(-1) ** l * det3([[r[c] for c in range(4) if c != l] for r in rows]) for l in range(4)]

def h5(order, g):
    pos = {s: t for t, s in enumerate(order)}; val = lambda s: sum(g[:pos[s]])
    return [val(s) - val(0) for s in (1, 2, 3, 4)]

def planes(order, g):
    return [[int(r == c) for c in range(4)] for r in range(4)] + [[1, 1, 1, 1], h5(order, g)]

def sgn(x): return (x > 0) - (x < 0)

def dot(h, x): return sum(a * b for a, b in zip(h, x))

def _half(v): return 0 if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else 1

def cyc_sort(items):
    """items (2-vector, payload): sorted by angle in [0, 2 pi), exact"""
    import functools
    def cmp(a, b):
        ha, hb = _half(a[0]), _half(b[0])
        if ha != hb: return ha - hb
        c = a[0][0] * b[0][1] - a[0][1] * b[0][0]
        return -1 if c > 0 else (1 if c < 0 else 0)
    return sorted(items, key=functools.cmp_to_key(cmp))

class Chamber:
    """the planes, triple points and line structures of one chamber at an integer sample point"""
    def __init__(self, order, g=(1, 2, 3, 5)):
        self.order = tuple(order); self.g = g; H = planes(order, g); self.H = H
        self.X = {t: cof([H[i] for i in t]) for t in itertools.combinations(range(6), 3)}
        for S in itertools.combinations(range(6), 4): assert det4([H[i] for i in S]) != 0
        self.lines = {}
        for i, j in itertools.combinations(range(6), 2):
            oth = [k for k in range(6) if k not in (i, j)]; a, b = oth[0], oth[1]
            phi = lambda w: (dot(H[a], w), dot(H[b], w))           # an isomorphism of the line {H_i = H_j = 0} onto R^2
            rays = []
            for k in oth:
                X = self.X[tuple(sorted((i, j, k)))]
                for c in (1, -1):
                    w = [c * x for x in X]; rays.append((phi(w), (k, c, w)))
            rays = [p for _, p in cyc_sort(rays)]
            # consecutive rays span less than pi: their sum lies inside the open sector between them
            sect = []
            for t in range(8):
                w = [x + y for x, y in zip(rays[t][2], rays[(t + 1) % 8][2])]
                sv = tuple(sgn(dot(H[l], w)) for l in oth); assert 0 not in sv
                sect.append(sv)
            assert len(set(sect)) == 8
            labels = [r[0] for r in rays]; assert all(labels[t] == labels[(t + 4) % 8] for t in range(4))
            self.lines[(i, j)] = (oth, rays, sect)

def tri(*a): return tuple(sorted(a))

def case_rows(ch, pairs, S, non, tau):
    """for a sign vector tau: None if a vertex has no sector (no drawing), else a list of alternatives (one per choice of the side of
    the angle for pairs separated by all four other circles); each alternative is a dict:
       inside: {triple: future sign c (c X is future)}, outside: set of triples with Q > 0 forced, arcs: [(P, cP, R, cR)] boundary rays
       of the sector of a pair with K empty, four: {pair: frozenset of the signed triple points chosen}"""
    base_in = {}; outside = set(); arcs = []; choices = []
    for (i, j), vs in sorted(pairs.items()):
        oth, rays, sect = ch.lines[(i, j)]
        sides = [{k: S[(v, k)] for k in oth} for v in vs]
        tgt = [tuple(tau[k] * sd[k] for k in oth) for sd in sides]
        if tgt[0] not in sect or tgt[1] not in sect: return None
        a0, a1 = sect.index(tgt[0]), sect.index(tgt[1])
        K = {k for k in oth if sides[0][k] != sides[1][k]}
        if not K:
            assert a0 == a1
            P, R = rays[a0], rays[(a0 + 1) % 8]
            arcs.append((tri(i, j, P[0]), P[1], tri(i, j, R[0]), R[1]))
            for k in oth: outside.add(tri(i, j, k))
            continue
        fwd = [rays[(a0 + 1 + t) % 8] for t in range((a1 - a0) % 8)]; bwd = [rays[(a1 + 1 + t) % 8] for t in range((a0 - a1) % 8)]
        for k in oth:
            if k not in K: outside.add(tri(i, j, k))
        if len(K) < 4:
            path = fwd if len(fwd) == len(K) else bwd
            assert len(path) == len(K) and sorted(r[0] for r in path) == sorted(K)
            for r in path:
                t, c = tri(i, j, r[0]), r[1]
                if base_in.get(t, c) != c: return 'conflict'
                base_in[t] = c
        else:
            assert len(fwd) == len(bwd) == 4
            choices.append(((i, j), [frozenset((tri(i, j, r[0]), r[1]) for r in path) for path in (fwd, bwd)]))
    for (i, j) in non:
        for k in range(6):
            if k not in (i, j): outside.add(tri(i, j, k))
    alts = []
    for pick in itertools.product(*[opts for _, opts in choices]):
        ins = dict(base_in); ok = True
        for st in pick:
            for t, c in st:
                if ins.get(t, c) != c: ok = False
                ins[t] = c
        if not ok: continue
        alts.append({'inside': ins, 'outside': set(outside), 'arcs': list(arcs), 'four': {pr: st for (pr, _), st in zip(choices, pick)}})
    return alts

def linear_rows(alt):
    """the valid rows (s, a, b), a <= b, of an alternative (Lemma 10.1): outside points, inside points, pairs of future inside points,
    the end rays of a sector holding both vertices"""
    lin = set(); ins = alt['inside']
    for t in alt['outside']: lin.add((1, t, t))
    for t in ins: lin.add((-1, t, t))
    for a, b in itertools.combinations(sorted(ins), 2): lin.add((-ins[a] * ins[b], a, b))
    for P, cP, R, cR in alt['arcs']:
        a, b = sorted((P, R)); lin.add((-cP * cR, a, b))
    return lin

def orient_triples(C, X, S, N=6):
    """the triples of the orientation lemma (Lemma 10.2), read from the coherent cyclic orders C (disc on the left):
    [(c, (x, y, z) in the order of the pattern, a_x a_y a_z)] for the patterns xxyyzz (R1) and xxyzyz (R2)"""
    out = []
    for c in range(N):
        L = C[c]; lab = [next(o for o in X[v] if o != c) for v in L]
        others = sorted(set(lab))
        for trip in itertools.combinations(others, 3):
            seq = [(x, v) for x, v in zip(lab, L) if x in trip]; n = len(seq); assert n == 6
            adj = {x: any(seq[q][0] == x and seq[(q + 1) % n][0] == x for q in range(n)) for x in trip}
            na = sum(adj.values())
            if na == 3:                                            # R1: three caps; their order along c
                firsts = []
                for q in range(n):
                    if seq[q][0] == seq[(q + 1) % n][0]: firsts.append(seq[q][0])
                xyz = firsts; assert sorted(xyz) == sorted(trip)
                a = 1
                for x in xyz:
                    o = next(y for y in xyz if y != x); v = next(v for y, v in seq if y == o); a *= S[(v, x)]
            elif na == 1:                                          # R2: cap x, then the interleaved chords in the order met after xx
                x = next(t for t in trip if adj[t])
                q = next(q for q in range(n) if seq[q][0] == x and seq[(q - 1) % n][0] == x)      # second x of the pair
                y, z = seq[(q + 1) % n][0], seq[(q + 2) % n][0]; assert {x, y, z} == set(trip) and y != z
                xyz = [x, y, z]; a = 1
                vy = next(v for t, v in seq if t == y); vx = next(v for t, v in seq if t == x)
                a *= S[(vy, x)] * S[(vx, y)] * S[(vx, z)]
            else: continue
            out.append((c, tuple(xyz), a))
    return out

def orient_ok(ch, trips, tau):
    vals = set()
    for c, (x, y, z), a in trips:
        d = det4([ch.H[c], ch.H[x], ch.H[y], ch.H[z]]); assert d != 0
        vals.add(tau[c] * tau[x] * tau[y] * tau[z] * a * sgn(d))
        if len(vals) > 1: return False
    return True

def case_key(ch, tau, p):
    """signs of the 15 minors of the oriented planes tau_c H_c, rows in the order of the original labels (original x = plane p[x]),
    up to a common sign"""
    out = []
    for Sx in itertools.combinations(range(6), 4):
        d = det4([[tau[p[x]] * h for h in ch.H[p[x]]] for x in Sx]); out.append(sgn(d))
    return tuple(x * out[0] for x in out)

def enumerate_cases(arr, p, orient=True, g=(1, 2, 3, 5)):
    """all cases of the relabelled arrangement (old curve c is plane p[c]): list of (order, tau, alt, key)"""
    X, S, C, pairs = arr.relabel(p); non = [pr for pr in itertools.combinations(range(6), 2) if pr not in pairs]
    trips = orient_triples(C, X, S) if orient else []
    out = []; nconf = 0
    for order in itertools.permutations(range(5)):
        ch = Chamber(order, g)
        for tt in itertools.product((1, -1), repeat=5):
            tau = (1,) + tt
            alts = case_rows(ch, pairs, S, non, tau)
            if alts is None: continue
            if alts == 'conflict': nconf += 1; continue
            if orient and not orient_ok(ch, trips, tau): continue
            key = case_key(ch, tau, p)
            for alt in alts: out.append((order, tau, alt, key))
    return out
