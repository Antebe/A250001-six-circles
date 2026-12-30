"""Independent geometry: circles (exact integers) -> cyclic sequences of crossings on each circle.
Rigorous: pair classification in exact integers, angular order with ball arithmetic (python-flint arb);
an order is accepted only if all angle balls on a circle are pairwise disjoint.
Token on circle i: (j, 'E') = circle i, run counterclockwise, enters the disc of j;  (j, 'L') = leaves it."""
from fractions import Fraction
from flint import arb, ctx
from functools import cmp_to_key


class Undecided(Exception): pass


def _cmp(p, q):
    if p[0] < q[0]: return -1          # rigorous comparisons of balls
    if p[0] > q[0]: return 1
    raise Undecided


def ints_exact(strs):
    fr = [Fraction(float(s)) for s in strs]
    D = max(f.denominator for f in fr)            # all denominators are powers of two
    return [int(f * D) for f in fr]


def ints_rounded(strs, bits):
    return [int(round(float(s) * (1 << bits))) for s in strs]


def pair_data(circ):
    n = len(circ); pairs = {}
    for i in range(n):
        xi, yi, qi = circ[i][0], circ[i][1], (circ[i][2] if len(circ[i]) == 4 else circ[i][2] ** 2)      # qi = square of the radius
        if qi <= 0 or (len(circ[i]) == 3 and circ[i][2] <= 0): return None, 'radius'
        for j in range(i + 1, n):
            xj, yj, qj = circ[j][0], circ[j][1], (circ[j][2] if len(circ[j]) == 4 else circ[j][2] ** 2)
            dx, dy = xj - xi, yj - yi
            d2 = dx * dx + dy * dy
            if d2 == 0:
                if qi == qj: return None, 'same circle'
                continue
            Ai = d2 + qi - qj
            G = 4 * d2 * qi - Ai * Ai
            if G == 0: return None, 'tangent'
            if G < 0: continue
            pairs[(i, j)] = (dx, dy, Ai, d2 + qj - qi, G)
    return pairs, None


def directions(i, j, pairs):
    """vectors (as arb pairs) from the centre of i to its two crossings with j: (leave point, enter point)"""
    if i < j: dx, dy, A, _, G = pairs[(i, j)]
    else:
        dx, dy, _, A, G = pairs[(j, i)]; dx, dy = -dx, -dy
    s = arb(G).sqrt()
    L = (arb(A * dx) - s * dy, arb(A * dy) + s * dx)      # A d + s d^perp : left of c_i -> c_j : i leaves j
    E = (arb(A * dx) + s * dy, arb(A * dy) - s * dx)      # right: i enters j
    return L, E


def seqs(circ, prec=192, maxprec=1 << 16):
    n = len(circ)
    pairs, why = pair_data(circ)
    if pairs is None: return None, why
    while prec <= maxprec:
        ctx.prec = prec
        out = []; good = True
        for i in range(n):
            vecs = []
            for j in range(n):
                if j == i or (min(i, j), max(i, j)) not in pairs: continue
                L, E = directions(i, j, pairs)
                vecs.append((L, j, 'L')); vecs.append((E, j, 'E'))
            order = None
            for frame in (0, 1):
                items = []
                for (vx, vy), j, t in vecs:
                    a = arb.atan2(vy, vx) if frame == 0 else arb.atan2(-vx, vy)     # frame 1: turned by a quarter
                    items.append((a, j, t))
                if not all(a.is_finite() for a, _, _ in items): continue
                try: items.sort(key=cmp_to_key(_cmp))
                except Undecided: continue
                if all(not items[k][0].overlaps(items[k + 1][0]) and items[k][0] < items[k + 1][0] for k in range(len(items) - 1)):
                    order = [(j, t) for _, j, t in items]; break
            if order is None: good = False; break
            out.append(order)
        if good: return out, None
        prec *= 2
    return None, 'not separated'


def sides(circ, prec=256):
    """for each crossing pair (i,j), i<j: the two points (first = i enters j) and for each other circle k: -1 inside, +1 outside"""
    ctx.prec = prec
    n = len(circ); pairs, why = pair_data(circ); res = {}
    for (i, j), (dx, dy, Ai, Aj, G) in pairs.items():
        xi, yi, ri = circ[i]; d2 = dx * dx + dy * dy; s = arb(G).sqrt()
        pts = []
        for sg in (1, -1):                      # +1: enter point of i (right), -1: leave point
            px = arb(xi) + (arb(Ai * dx) + sg * s * dy) / (2 * d2)
            py = arb(yi) + (arb(Ai * dy) - sg * s * dx) / (2 * d2)
            row = {}
            for k in range(n):
                if k in (i, j): continue
                xk, yk, rk = circ[k]
                v = (px - xk) ** 2 + (py - yk) ** 2 - rk * rk
                if v > 0: row[k] = 1
                elif v < 0: row[k] = -1
                else: raise ValueError('undecided side')
            pts.append(row)
        res[(i, j)] = pts
    return res


def fmt(order):
    return '|'.join(' '.join(f'{j}{t}' for j, t in c) for c in order)
