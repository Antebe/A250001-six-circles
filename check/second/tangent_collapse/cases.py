"""cases: my own enumeration of the cases of paper section 10 (Lemma 10.1, the orientation rule of Lemma 10.2, keys of 10.3).
Written for this review from the paper; it uses no repository code.  All decisions are signs of 4x4 minors of the planes or of
brackets of points on a line (= minor times a 2x2 minor of two planes), which are polynomials with one-signed coefficients in the
open chamber (checked in frame.Frame and in Geo below), so they are read exactly at one rational point of the chamber.

A case: order, tau (tau_0 = 1), and for every crossing pair whose two vertices are separated by all four other planes the choice
of the inside arc ('fwd' or 'bwd' from the sector of the first vertex).  Content of a case (dict):
  side[t]    +1 outside, -1 inside, for all 20 triple points t (on a crossing line inside iff the third plane separates the two
             vertices; on a non-crossing line outside)
  fut[t]     for inside points: the sign c such that c X_t is future
  sector[e]  for a crossing pair e whose vertices lie in one sector: (P, cP, R, cR), the signed boundary rays, cP X_P first
  lin        set of (s, a, b), a <= b: rows s Q(X_a, X_b) > 0 without lens parameters
  inner      inner vectors: ('pt', t, c) and ('chord', e, P, cP, R, cR) (chord point cP X_P + z cR X_R, z > 0)
  key        signs of the 15 minors of the oriented planes tau_c H_c in the original labels, up to a common sign"""
import itertools
from fractions import Fraction
import frame as FR

SAMPLE = (Fraction(2), Fraction(3), Fraction(5), Fraction(7))


def sgn(x): return (x > 0) - (x < 0)


def relabel(A, p):
    C = {p[c]: L for c, L in A['C'].items()}; X = {v: (p[a], p[b]) for v, (a, b) in A['X'].items()}
    S = {(v, p[k]): s for (v, k), s in A['S'].items()}
    return {'N': A['N'], 'V': A['V'], 'C': C, 'X': X, 'S': S}


def pair_data(B):
    """crossing pairs (i < j) -> [(v, {k: +-1})] for the two vertices; non-crossing pairs"""
    P = {}
    for v, (a, b) in sorted(B['X'].items()):
        i, j = min(a, b), max(a, b); P.setdefault((i, j), []).append((v, {k: (1 if B['S'][(v, k)] else -1) for k in range(6) if k not in (i, j)}))
    assert all(len(L) == 2 for L in P.values())
    non = [e for e in itertools.combinations(range(6), 2) if e not in P]
    return P, non


# ---- the orientation rule (Lemma 10.2 with ORIENTATION_RULES.md): triples on a circle with the patterns xxyyzz and xxyzyz
def coherent(B):
    """u[c] = +-1 such that C[c] (reversed where u = -1) all have the positive side on one side; None if not determined.
    At a crossing of i and j, with both oriented with the positive side on the left, exactly one of them enters the positive side of the other."""
    C, X, S = B['C'], B['X'], B['S']; rel = {}
    def enters(c, v, o):
        L = C[c]; n = len(L); p = L.index(v)
        w = L[(p + 1) % n]
        if o not in X[w]: return 1 if S[(w, o)] else -1
        w = L[(p - 1) % n]
        if o not in X[w]: return -1 if S[(w, o)] else 1
        return None
    for v, (i, j) in X.items():
        a, b = enters(i, v, j), enters(j, v, i)
        if a is None or b is None: continue
        r = -a * b; key = (min(i, j), max(i, j))
        if rel.setdefault(key, r) != r: return None
    u = {0: 1}; todo = [0]
    while todo:
        x = todo.pop()
        for (i, j), r in rel.items():
            if x in (i, j):
                y = j if x == i else i
                if y not in u: u[y] = u[x] * r; todo.append(y)
                elif u[y] != u[x] * r: return None
    return u if len(u) == 6 else None


def orient_triples(B):
    """[(c, (i, j, k), w)]: the rule says  w * tau_c tau_i tau_j tau_k * sign det[H_c, H_i, H_j, H_k]  is the same for all entries"""
    u = coherent(B); assert u is not None, 'no coherent orientation'
    C, X, S = B['C'], B['X'], B['S']; out = []
    for c, L in C.items():
        lab = [X[v][0] if X[v][1] == c else X[v][1] for v in L]
        for i, j, k in itertools.combinations(sorted(set(lab)), 3):
            seq = [x for x in lab if x in (i, j, k)]; n = len(seq)
            adj = [q for q in range(n) if seq[q] == seq[q - 1]]          # positions q with seq[q - 1] == seq[q]
            if len(adj) == 3: pat = 'R1'
            elif len(adj) == 1 and n == 6:
                q = adj[0]; rest = [seq[(q + 1 + t) % n] for t in range(4)]
                pat = 'R2' if rest[0] != rest[1] and rest[0] == rest[2] and rest[1] == rest[3] else None
            else: pat = None
            if pat is None: continue
            if pat == 'R1': col = [seq[q] for q in range(n) if seq[q] != seq[q - 1]]
            else: q = adj[0]; col = [seq[q], seq[(q + 1) % n], seq[(q + 2) % n]]
            O = 1 if col in ([i, j, k], [j, k, i], [k, i, j]) else -1
            def side_of(x, y):          # side of x at an end of the chord y (y does not cross x inside the disc)
                v = next(v for v in L if y in X[v]); return 1 if S[(v, x)] else -1
            if pat == 'R1': a = side_of(i, j) * side_of(j, i) * side_of(k, i)
            else:
                x = col[0]; a = 1
                for z in (i, j, k): a *= side_of(z, col[1]) if z == x else side_of(z, x)
            out.append((c, (i, j, k), O * u[c] * a))
    return out


# ---- geometry of the lines at the sample point
def angle_key(u):
    x, y = u; return (0 if (y > 0 or (y == 0 and x > 0)) else 1)


def ccw_sort(items):
    """items (label, 2D vector) sorted by angle counterclockwise from the positive x axis, exactly"""
    import functools
    def cmp(a, b):
        ha, hb = angle_key(a[1]), angle_key(b[1])
        if ha != hb: return ha - hb
        cr = a[1][0] * b[1][1] - a[1][1] * b[1][0]
        return -1 if cr > 0 else (1 if cr < 0 else 0)
    return sorted(items, key=functools.cmp_to_key(cmp))


class Geo:
    """per order: for every pair e the 8 signed rays (k, s) in ccw order and the sign vectors of H_k on the 8 sectors"""
    def __init__(s, order, g=SAMPLE):
        s.F = FR.Frame(order); H, X = s.F.num(g); s.Hn, s.Xn = H, X; s.lines = {}
        for e in itertools.combinations(range(6), 2):
            oth = [k for k in range(6) if k not in e]; P = {k: X[tuple(sorted(e + (k,)))] for k in oth}
            a, b = P[oth[0]], P[oth[1]]
            r0, r1 = next((r0, r1) for r0, r1 in itertools.combinations(range(4), 2) if a[r0] * b[r1] - a[r1] * b[r0] != 0)
            # the bracket in these coordinates is a 4x4 minor times a 2x2 minor of two planes: both one-signed in the chamber
            pl = [FR.peval(p, g) for p in s.F.H[e[0]]], [FR.peval(p, g) for p in s.F.H[e[1]]]
            items = []
            for k in oth:
                for sg in (1, -1): items.append(((k, sg), (sg * P[k][r0], sg * P[k][r1])))
            rays = [lab for lab, _ in ccw_sort(items)]
            vec = lambda lab: [lab[1] * x for x in P[lab[0]]]
            sv = []
            for t in range(8):
                y = [p + q for p, q in zip(vec(rays[t]), vec(rays[(t + 1) % 8]))]
                sv.append(tuple(sgn(FR.dot(H[k], y)) for k in oth))
            assert all(0 not in v for v in sv) and len(set(sv)) == 8
            s.lines[e] = (oth, rays, sv, (r0, r1))


def describe(B, P, non, geo, tau, choice):
    """the case for (order of geo, tau, choice = {pair: 'fwd' | 'bwd'} for four-separated pairs); None if impossible"""
    side = {}; fut = {}; sector = {}; inner = []; four = []; vsec = {}; insarc = {}
    for e, ((v1, s1), (v2, s2)) in sorted(P.items()):
        oth, rays, sv, _ = geo.lines[e]
        t1 = tuple(tau[k] * s1[k] for k in oth); t2 = tuple(tau[k] * s2[k] for k in oth)
        if t1 not in sv or t2 not in sv: return None
        a0, a1 = sv.index(t1), sv.index(t2); K = sorted(k for k in oth if s1[k] != s2[k]); vsec[e] = (a0, a1)
        if a0 == a1:
            if K: return None
            Pl, Rl = rays[a0], rays[(a0 + 1) % 8]; sector[e] = (tuple(sorted(e + (Pl[0],))), Pl[1], tuple(sorted(e + (Rl[0],))), Rl[1])
            ins = []
        else:
            fwd = [rays[(a0 + 1 + t) % 8] for t in range((a1 - a0) % 8)]; bwd = [rays[(a0 - t) % 8] for t in range((a0 - a1) % 8)]
            if len(K) < 4: ins = fwd if len(fwd) == len(K) else bwd
            else: four.append(e); ins = fwd if choice.get(e, 'fwd') == 'fwd' else bwd
            if sorted(k for k, _ in ins) != K: return None
        insarc[e] = list(ins)
        for k, sg in ins:
            t = tuple(sorted(e + (k,)))
            if t in fut and fut[t] != sg: return None
            fut[t] = sg
            if side.setdefault(t, -1) != -1: side[t] = 'conflict'
        for k in oth:
            if k not in K:
                t = tuple(sorted(e + (k,)))
                if side.setdefault(t, 1) != 1: side[t] = 'conflict'
    for e in non:
        for k in range(6):
            if k in e: continue
            t = tuple(sorted(e + (k,)))
            if side.setdefault(t, 1) != 1: side[t] = 'conflict'
    lin = set()
    for t, w in side.items():
        if w in (1, -1): lin.add((w, t, t))
    for e, (Pt, cP, Rt, cR) in sector.items(): lin.add((-cP * cR, *sorted((Pt, Rt))))
    inner = [('pt', t, c) for t, c in sorted(fut.items())] + [('chord', e, *v) for e, v in sorted(sector.items())]
    pts = [(t, c) for t, c in sorted(fut.items())]
    for (t1, c1), (t2, c2) in itertools.combinations(pts, 2): lin.add((-c1 * c2, *sorted((t1, t2))))
    return {'side': side, 'fut': fut, 'sector': sector, 'lin': lin, 'inner': inner, 'four': four, 'vsec': vsec, 'insarc': insarc, 'cross': set(P), 'non': set(non),
            'conflict': any(w == 'conflict' for w in side.values())}


def key_of(F, tau, p):
    out = []
    for S in itertools.combinations(range(6), 4):
        rows = [p[x] for x in S]; perm_sign = 1
        # det of the rows H[p[x]] in the order of the original labels x: the sign of the sorted minor times the sign of the sorting permutation
        srt = sorted(rows)
        inv = sum(1 for a, b in itertools.combinations(range(4), 2) if rows[a] > rows[b]); perm_sign = (-1) ** inv
        s = F.msign[tuple(srt)] * perm_sign
        for x in S: s *= tau[p[x]]
        out.append(s)
    return tuple(x * out[0] for x in out)


_GEO = {}


def geo(order):
    if order not in _GEO: _GEO[order] = Geo(order)
    return _GEO[order]


def enumerate_cases(A, p, use_orient=True):
    """[(order, tau, choice, case)] for the arrangement A (repository conventions of C, X, S) in the gauge p (circle c -> plane p[c])"""
    B = relabel(A, p); P, non = pair_data(B); tr = orient_triples(B) if use_orient else []; out = []
    for order in itertools.permutations(range(5)):
        G = geo(order)
        for rest in itertools.product((1, -1), repeat=5):
            tau = (1,) + rest
            fours = [e for e, ((v1, s1), (v2, s2)) in sorted(P.items()) if all(s1[k] != s2[k] for k in s1)]
            for bits in itertools.product(('fwd', 'bwd'), repeat=len(fours)):
                ch = dict(zip(fours, bits)); cs = describe(B, P, non, G, tau, ch)
                if cs is None: continue
                if use_orient:
                    vals = {w * tau[c] * tau[i] * tau[j] * tau[k] * minor_sign(G.F, (c, i, j, k)) for c, (i, j, k), w in tr}
                    if len(vals) > 1: continue
                cs['key'] = key_of(G.F, tau, p); out.append((order, tau, ch, cs))
    return out


def minor_sign(F, rows):
    """sign of det[H_rows[0], .., H_rows[3]] in the chamber"""
    srt = tuple(sorted(rows)); inv = sum(1 for a, b in itertools.combinations(range(4), 2) if rows[a] > rows[b])
    return F.msign[srt] * (-1) ** inv
