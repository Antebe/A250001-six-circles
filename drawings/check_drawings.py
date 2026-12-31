"""check_drawings.py: a check of the tables of drawings that can be read in a few minutes.  Whole numbers and the Python standard library only; nothing is shared with the programs in ../check.

For every line of drawings_<N>.txt it finds the crossings of the circles and their order on each circle, builds the map of the drawing from this, and compares it with the arrangement of that number in ../arrangements.
It also counts the plane patterns of each arrangement (faces that can be the outer one, up to symmetry).  For N = 6 the sum has to be 16,985,679; with the 313,978 arrangements whose pieces have at most five
circles (paper, section 3) this proves  a(6) >= 17,299,657.
usage: python3 check_drawings.py [N (6)] [PROCESSES] [EVERY]        EVERY = 100: only every 100th line (for a quick look)"""
import lzma, os, sys
from functools import cmp_to_key
from math import isqrt
from multiprocessing import Pool, cpu_count
HERE = os.path.dirname(os.path.abspath(__file__))


def lines(name):
    f = f'{HERE}/{name}'
    with (open(f) if os.path.exists(f) else lzma.open(f + '.xz', 'rt')) as g: return g.read().split('\n')[:-1]


# ---- 1. from circles to a map.  A map is a list: end[d] = the other end of the piece of curve that begins with dart d; the darts of crossing v are 4v .. 4v + 3, counterclockwise.

def order_on_circle(C, i, bits):
    """the crossings on circle i, counterclockwise: [(j, True if circle i enters the disc of circle j there)]; None if 'bits' binary digits of the square roots are not enough"""
    x, y, r = C[i]; P = []
    for j, (u, v, s) in enumerate(C):
        if j == i: continue
        dx, dy = u - x, v - y; d2 = dx * dx + dy * dy
        if d2 in ((r + s) ** 2, (r - s) ** 2): raise ValueError('two circles touch')
        if not (r - s) ** 2 < d2 < (r + s) ** 2: continue                              # no crossing
        a = d2 + r * r - s * s; g = isqrt((4 * d2 * r * r - a * a) << 2 * bits)          # the crossings lie in the directions (a dx -+ g dy, a dy +- g dx); g = square root times 2^bits, rounded down
        a <<= bits; e = abs(dx) + abs(dy)                                               # e: bound for the error of a coordinate
        P += [(a * dx - g * dy, a * dy + g * dx, e, j, False), (a * dx + g * dy, a * dy - g * dx, e, j, True)]      # to the left of the direction to j: circle i leaves the disc; to the right: enters it
    def before(p, q):
        """-1 if p comes before q, starting at the direction (1, 0)"""
        for w in (p, q):
            if abs(w[1]) <= w[2]: raise LookupError                                     # above or below the axis?
        if (p[1] > 0) != (q[1] > 0): return -1 if p[1] > 0 else 1
        c = p[0] * q[1] - p[1] * q[0]                                                   # both in the same half plane: the sign of the cross product
        if abs(c) <= p[2] * (abs(q[0]) + abs(q[1]) + q[2]) + q[2] * (abs(p[0]) + abs(p[1]) + p[2]): raise LookupError
        return -1 if c > 0 else 1
    try: P.sort(key=cmp_to_key(before))
    except LookupError: return None
    return [(j, enters) for _, _, _, j, enters in P]


def order(C, i):
    """order_on_circle with as many digits as necessary.  If a crossing lies exactly beside the centre, no number of digits is enough; then the picture is turned by an angle with whole numbers (3-4-5, 5-12-13, ...)."""
    for p, q, h in ((1, 0, 1), (3, 4, 5), (5, 12, 13), (8, 15, 17)):
        T = [(p * x - q * y, q * x + p * y, h * r) for x, y, r in C]
        for bits in (40, 200, 1000):
            o = order_on_circle(T, i, bits)
            if o is not None: return o
    raise ValueError('crossings cannot be told apart')                                  # for instance: three circles have a common point


def map_of(C):
    n = len(C); O = [order(C, i) for i in range(n)]; number = {}                         # a crossing: (the circle that enters, the circle that leaves)
    for i in range(n):
        for j, enters in O[i]: number.setdefault((i, j) if enters else (j, i), len(number))
    end = [None] * (4 * len(number))
    for i in range(n):
        for (j, a), (k, b) in zip(O[i], O[i][1:] + O[i][:1]):
            # where circle i enters disc j, counterclockwise: j forwards 0, i forwards 1, j backwards 2, i backwards 3
            p = 4 * number[(i, j) if a else (j, i)] + (1 if a else 0); q = 4 * number[(i, k) if b else (k, i)] + (3 if b else 2); end[p], end[q] = q, p
    return end


# ---- 2. are two maps the same?

def isomorphisms(A, B, all_of_them):
    """the maps from A onto B, as lists of darts; mirror images are allowed.  One dart and the direction determine everything."""
    found = []
    if len(A) != len(B): return found
    for start in range(len(B)):
        for turn in (1, -1):
            image = [None] * (len(A) // 4); image[0] = (start, turn); todo = [0]; good = True         # image[v]: where the dart 4v goes
            to = lambda d: (image[d >> 2][0] & ~3) | ((image[d >> 2][0] + turn * (d & 3)) & 3)
            while todo and good:
                v = todo.pop()
                for d in range(4 * v, 4 * v + 4):
                    w = A[d]; z = B[to(d)]
                    if image[w >> 2] is None: image[w >> 2] = ((z & ~3) | ((z - turn * (w & 3)) & 3), turn); todo.append(w >> 2)
                    elif to(w) != z: good = False; break
            if good:
                found.append(([to(d) for d in range(len(A))], turn))
                if not all_of_them: return found
    return found


def plane_patterns(A):
    """the number of faces of the map A, counted up to its symmetries"""
    face = [None] * len(A); n = 0                                                        # the face on the left of a dart: at the other end take the next dart clockwise
    for d in range(len(A)):
        if face[d] is None:
            while face[d] is None: face[d] = n; d = (A[d] & ~3) | ((A[d] + 3) & 3)
            n += 1
    if n != len(A) // 4 + 2: raise ValueError('not a connected map on the sphere')
    group = list(range(n))
    def root(f):
        while group[f] != f: f = group[f]
        return f
    for image, turn in isomorphisms(A, A, True):
        for d in range(len(A)): group[root(face[d])] = root(face[image[d] if turn == 1 else A[image[d]]])       # a reflection exchanges left and right
    return sum(group[f] == f for f in range(n))


def check(task):
    line, code = task; v = [int(w) for w in line.split()[1:]]; C = list(zip(v[0::3], v[1::3], v[2::3]))
    A = [4 * (ord(code[k]) - 48) + ord(code[k + 1]) - 48 for k in range(0, len(code), 2)]
    try: ok = min(v[2::3]) > 0 and all(A[A[d]] == d != A[d] for d in range(len(A))) and bool(isomorphisms(A, map_of(C), False)); return ok, plane_patterns(A)
    except ValueError: return False, 0


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6; procs = int(sys.argv[2]) if len(sys.argv) > 2 else cpu_count(); step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    codes = lines(f'../arrangements/arr_{n}.txt'); L = lines(f'drawings_{n}.txt')[::step]; number = [int(l.split(None, 1)[0]) for l in L]; good = total = 0
    with Pool(procs) as pool:
        for i, (ok, k) in zip(number, pool.imap(check, ((l, codes[i]) for l, i in zip(L, number)), chunksize=200)):
            if ok: good += 1; total += k
            else: print('line of arrangement', i, 'is not a drawing of it')
    print(f'{n} circles: {len(L)} lines, {len(set(number))} different arrangements of {len(codes)}, {good} drawings correct, plane patterns together {total}')
    if n == 6 and step == 1 and good == len(L) == len(set(number)): print(f'a(6) >= {total} + 313978 = {total + 313978}')
    sys.exit(good != len(L) or len(set(number)) != len(L))
