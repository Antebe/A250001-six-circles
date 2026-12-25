"""colverify: exact check of collapse certificates (certs/collapse/<id>.json.gz, written by explore/fresh/collapse/coljoin.py).

Claim proved by a file: the arrangement is not drawable.  The argument (explore/fresh/collapse/NOTES.md has the full proof):
Let c be a circle that crosses at least three others and s a side of c without a digon at c and without a circle inside that does not meet c.  Suppose there is a drawing.  With the other five circles
in general position, shrink c inside s until its first triangle T1 has collapsed to a point P1, then in the circles tangent to c at P1 until a second triangle T2 has collapsed to P2 (triangle faces of s
with an edge on c and different apexes; pairs() lists all possible pairs), then turn c about P1, P2 in a direction of our choice until one of the events of that direction happens (events()): 
  tri T   a third triangle has collapsed;      tan T y   c is tangent to the circle y at the collapsed point of T;      others (no certificate is accepted for them).
The result is a limit drawing: the quadric Q is the same, the six planes are in general position, c = the plane given by the event, and every constraint of an ordinary certificate (prodverify.py) holds with
>= 0 instead of > 0, for some case of the enumeration.  It satisfies  Q(X_T, X_T) = 0  for the collapsed triangles and  Q(X_T, X_cyz) = 0  (all z) for a tangency.  The limit drawings of one kind that
arise from one drawing contain, in the coordinates (gaps g, quadric q), a relatively open subset of the irreducible variety V = {q in the solution space of these equations}: every constraint whose polynomial
does not vanish identically on V is > 0 at some of them, at all of them outside a thin set, and they lie in an open box of the tiling.
Certificates.  The equations are written in a gauge in which all circles that occur in them are planes 0..4, so they are linear equations for q with constant coefficients; q = P r with an integer matrix P,
P P = m P, image = the solutions.  A run is a part of prodverify.py whose identities are checked for q = P r; a strictly positive term must have a polynomial that is not identically zero after q = P r.
Keys.  A limit drawing has a key (prodverify.case_key), like a drawing.  A key that ordinary parts refute needs no run: next to a limit drawing there are drawings with the same key.
Accepted when for every pair (T1, T2) there is a direction such that for every key that the ordinary parts leave open and for every event of the direction a run of (T1, T2, event) or of (T1, T2) refutes the key.
Checked here from the arrangement alone: the conditions on (c, s), the triangle faces and pairs, the events, the equations, and everything that prodverify.py checks for a part.
File: {'id', 'class': 'collapse', 'chi', 'vsplit', 'c', 's', 'parts': [ordinary parts], 'runs': [{'T': [T1, T2], 'ev': null | ['tri', T] | ['tan', T, y], 'perm', 'cases'}], 'nums'}
Prints "6 <id> collapse" for every verified id (stdout), diagnostics on stderr.      usage: colverify.py < ids      env CERTDIR"""
import sys, os, json, gzip, glob, gc, itertools
from fractions import Fraction
from math import lcm
sys.path[:0] = ['.', 'work_qlp']; import hyp_lp, subdiv, prodverify as PV
if not __debug__: raise SystemExit('colverify: python -O removes the assertions, run without it')
CERTDIR = os.environ.get('CERTDIR', '../certs/collapse')


# ---- the arrangement: C[c] = the vertices on c in cyclic order, X[v] = the two circles of a vertex, S[v, c] = the side of c on which the vertex v lies (v not on c)
class Arr:
    """faces of a connected arrangement from C, X, S.  An edge is (c, frozenset of its two end vertices, its number on c); a flag is an edge with a side of its circle; two flags belong to the same corner of a
    face at a vertex of c and y when the edge of c lies on the side t of y, the edge of y on the side s of c, and the flags have the sides s and t"""
    def __init__(s, A):
        s.C, s.X, s.S = A['C'], A['X'], A['S']
        if any(len(L) < 2 for L in s.C.values()): raise ValueError('a circle without crossings')
        E = s.E = {c: [(c, frozenset((L[k], L[(k + 1) % len(L)])), k) for k in range(len(L))] for c, L in s.C.items()}; up = {(e, t): (e, t) for c in E for e in E[c] for t in (0, 1)}
        def find(f):
            while up[f] != f: f = up[f]
            return f
        for v, (a, b) in s.X.items():
            for c, y in ((a, b), (b, a)):
                for e in s.at(c, v):
                    t = s.lies(e, y)
                    for g in s.at(y, v): up[find((e, s.lies(g, c)))] = find((g, t))
        F = {}
        for f in up: F.setdefault(find(f), []).append(f)
        s.faces = [frozenset(f) for f in F.values()]
        if len(s.X) - sum(map(len, E.values())) + len(s.faces) != 2: raise ValueError('not a connected arrangement on the sphere')
        s.face = {f: g for g in s.faces for f in g}

    def at(s, c, v): return [e for e in s.E[c] if v in e[1]] if len(s.C[c]) > 2 else s.E[c]

    def lies(s, e, y):
        """the side of y on which the edge e of another circle c lies"""
        c, _, k = e; L = s.C[c]; n = len(L); two = [j for j, v in enumerate(L) if y in s.X[v]]; assert len(two) == 2 and len(L) == len(set(L)); i, j = two
        inner = [L[m] for m in range(i + 1, j)]; outer = [L[m % n] for m in range(j + 1, i + n)]; a = {s.S[v, y] for v in inner}; b = {s.S[v, y] for v in outer}; assert len(a) < 2 and len(b) < 2 and not a & b
        t = a.pop() if a else 1 - b.pop() if b else 0                                   # c meets only y: the two edges are interchangeable
        return t if i <= k < j else 1 - t


def circles(f): return sorted(e[0] for e, _ in f)


def triangles(R, c, s):
    """the triangle faces on the side s with one edge on c: (triple of circles, base edge, apex, removed edges)"""
    out = []
    for f in R.faces:
        base = [e for e, t in f if e[0] == c and t == s]
        if len(f) == 3 and len(base) == 1 and len(set(circles(f))) == 3: rest = [e for e, _ in f if e[0] != c]; ap, = rest[0][1] & rest[1][1]; out.append((tuple(circles(f)), base[0], ap, frozenset(e for e, _ in f)))
    return out


def side_ok(R, c, s):
    nb = {o for p in R.X.values() if c in p for o in p if o != c}
    if len(nb) < 3: return 'c crosses fewer than three circles'
    if any(len(f) == 2 and any(e[0] == c and t == s for e, t in f) for f in R.faces): return 'a digon at c on this side'
    if any(y != c and y not in nb and any(R.S[v, c] == s for v, p in R.X.items() if y in p) for y in range(6)): return 'a circle inside the side that does not meet c'
    return None


def pairs(R, c, s): return [(a, b) for a, b in itertools.combinations(triangles(R, c, s), 2) if a[2] != b[2]]


def events(R, c, s, T1, T2):
    """[events of the direction in which the arc of c after T1 and before T2 (cyclic order) moves into s, events of the other direction]"""
    E = R.E[c]; n = len(E); j1, j2 = T1[1][2], T2[1][2]; gone = T1[3] | T2[3]; foot = {v: T for T in (T1, T2) for v in T[1][1]}; out = []
    def moves(arc, sd):
        ev = set()
        for e in arc:
            f = R.face[e, sd]; rest = [g for g, _ in f if g != e and g not in gone]; at = [v for v in e[1] if v in foot]
            if len(rest) == 1 and len(at) < 2: ev.add(('tan', foot[at[0]][0], rest[0][0]) if at else ('dig', rest[0][0]))
            if len(rest) == len(f) - 1 == 2 and not at: ev.add(('tri', tuple(circles(f))))      # (four edges c a c b, a collapsed base on c: a and b do not cross on this side of c, e cannot shrink to a point)
        nb = {o for p in R.X.values() if c in p for o in p if o != c}
        return ev | {('out', y) for y in range(6) if y != c and y not in nb and any(R.S[v, c] == sd for v, p in R.X.items() if y in p)}
    def meets(al):
        """circles y through P1 and P2: c turns into y when no crossing of two other circles lies between c and y (on the side s of c, on the side t of y that holds the arc al; or opposite to both)"""
        ev = set()
        for y in set(T1[0]) & set(T2[0]) - {c}:
            t = {R.S[v, y] for e in al for v in e[1] if v not in foot and y not in R.X[v]}; assert len(t) < 2
            if not t or not any(c not in p and y not in p and (R.S[v, c] == s) == (R.S[v, y] in t) for v, p in R.X.items()): ev.add(('eq', y))
        return ev
    for i, j in ((j1, j2), (j2, j1)):
        al = [E[(i + k) % n] for k in range(1, (j - i) % n)]; be = [E[(j + k) % n] for k in range(1, (i - j) % n)]; out.append(sorted(moves(al, s) | moves(be, 1 - s) | meets(al)))
    return out


# ---- the equations and the projection
def project(L):
    """integer matrix P with P P = m P, m > 0, and image = {q : l q = 0 for the rows l of L}; None when the rows are dependent"""
    R = [list(map(Fraction, l)) for l in L]; piv = []
    for a in range(len(R)):
        j = next((j for j in range(10) if R[a][j]), None)
        if j is None: return None
        piv.append(j); R[a] = [v / R[a][j] for v in R[a]]
        for b in range(len(R)):
            if b != a: f = R[b][j]; R[b] = [v - f * w for v, w in zip(R[b], R[a])]
    M = [[Fraction(int(i == j and i not in piv)) for j in range(10)] for i in range(10)]
    for a, j in enumerate(piv): M[j] = [Fraction(0) if k in piv else -R[a][k] for k in range(10)]
    m = lcm(*[v.denominator for r in M for v in r]); P = [[int(v * m) for v in r] for r in M]; mul = lambda A, B: [[sum(x * y for x, y in zip(r, k)) for k in zip(*B)] for r in A]
    assert mul(P, P) == [[m * v for v in r] for r in P] and not any(map(any, mul(L, P))) and sum(P[a][a] for a in range(10)) == m * (10 - len(L)); return P


def equations(p, c, T1, T2, ev):
    """rows of the linear equations for q in the gauge with the permutation p, or an error text"""
    H = [[int(i == j) for j in range(4)] for i in range(4)] + [[1] * 4]; used = {*T1, *T2, *(ev[1] if ev else ())}
    if any(p[x] == 5 for x in used): return 'a circle of the equations is the free plane of the gauge'
    def X(t):
        h = PV.cofactor([[{(0, 0, 0, 0): v} if v else {} for v in H[p[x]]] for x in sorted(t, key=lambda x: p[x])]); return [w.get((0, 0, 0, 0), 0) for w in h]
    def Q(a, b): return [a[i] * b[j] if i == j else a[i] * b[j] + a[j] * b[i] for i, j in PV.PAIRS]
    L = [Q(X(T1), X(T1)), Q(X(T2), X(T2))]
    if ev and ev[0] == 'tri': L.append(Q(X(ev[1]), X(ev[1])))
    if ev and ev[0] == 'tan': z = next(z for z in range(6) if z not in ev[1] and p[z] != 5); L.append(Q(X(ev[1]), X((c, ev[2], z))))
    return L


class PTerms(PV.Terms):
    """the constraints of a case for q = P r (P: class attribute); a term that must be strictly positive somewhere is refused when its polynomial vanishes identically"""
    P = None
    def get(s, term):
        key = json.dumps(term)
        if key in s.G: return None, s.G[key]
        err, F = super().get(term)
        if err: return err, None
        if len(F) != 55: return 'only terms of degree two in a run', None
        out = [{} for _ in range(55)]
        for (i, j), f in zip(PV.QQ, F):
            if not f: continue
            for k, a in enumerate(s.P[i]):
                if a:
                    for l, b in enumerate(s.P[j]):
                        if b: n = QI[min(k, l), max(k, l)]; out[n] = PV.padd(out[n], f, a * b)
        if (term[4] if term[0] == 'H' else term)[0] not in ('R', 'S') and not any(out): return 'a term vanishes on the solutions of the equations', None
        s.G[key] = out; s.F.clear(); return None, out
    def __init__(s, *a): super().__init__(*a); s.G = {}


QI = {tuple(q): n for n, q in enumerate(PV.QQ)}


def verify(i, A):
    """error text or None"""
    gc.disable()
    try:
        fn = f'{CERTDIR}/{i}.json.gz'; pieces = sorted(glob.glob(fn + '.part[0-9][0-9]'))
        if os.path.exists(fn) or not pieces:
            with gzip.open(fn, 'rt') as f: D = json.load(f)
        else: raw = b''.join(open(p, 'rb').read() for p in pieces); D = json.loads(gzip.decompress(raw)); del raw
    except OSError: return 'no certificate file'
    finally: gc.freeze(); gc.enable()
    if D.get('id') != i or D.get('class') != 'collapse': return 'id / class mismatch'
    PV.NUMS[:] = D.get('nums') or []; chiflag = int(D.get('chi', 0)); subdiv.VSPLIT = int(D.get('vsplit', 0)); c, s = D.get('c'), D.get('s')
    if chiflag not in (0, 1, 2) or c not in range(6) or s not in (0, 1): return 'bad header'
    R = Arr(A); err = side_ok(R, c, s)
    if err: return err
    need = [(a, b, events(R, c, s, a, b)) for a, b in pairs(R, c, s)]; ordinary = []; runs = {}; first = None
    for part in D.get('parts', []):
        err, keys = PV.verify_part(A, part.get('perm'), chiflag, part['cases'])
        if err: return 'ordinary part: ' + err
        ordinary.append(keys); first = first or keys
    for r in D['runs']:
        p = r['perm']; T1, T2 = [tuple(t) for t in r['T']]; ev = None if r['ev'] is None else (r['ev'][0], tuple(r['ev'][1]), *r['ev'][2:])
        if sorted(p) != list(range(6)): return 'bad permutation'
        if any(len(t) != 3 or sorted(set(t)) != list(t) or c not in t or t[0] < 0 or t[2] > 5 for t in (T1, T2, *([ev[1]] if ev else []))) or T1 == T2: return 'bad triangles of a run'
        if ev and not (len(ev) == 2 and ev[0] == 'tri' and ev[1] not in (T1, T2) or len(ev) == 3 and ev[0] == 'tan' and ev[1] in (T1, T2) and ev[2] in ev[1] and ev[2] != c): return 'bad event of a run'
        L = equations(p, c, T1, T2, ev)
        if type(L) is str: return L
        PTerms.P = project(L)
        if PTerms.P is None: return 'dependent equations'
        keep = PV.Terms; PV.Terms = PTerms
        try: err, keys = PV.verify_part(A, p, chiflag, r['cases'])
        finally: PV.Terms = keep
        if err: return f'run {T1} {T2} {ev}: ' + err
        runs.setdefault((frozenset((T1, T2)), ev), []).append(keys); first = first or keys
    if not first: return 'no cases'
    left = [k for k in first if not any(keys.get(k, True) for keys in ordinary)]; out = lambda pr, ev, k: any(keys.get(k, True) for keys in runs.get((pr, ev), []))
    for a, b, dirs in need:
        pr = frozenset((a[0], b[0]))
        if not (all(out(pr, None, k) for k in left) or any(all(out(pr, None, k) or out(pr, e, k) for k in left for e in d) for d in dirs)): return f'the pair {a[0]} {b[0]} is not refuted (events {dirs})'
    print(i, 'c', c, 's', s, 'pairs', [(a[0], b[0]) for a, b, _ in need], 'open keys', len(left), 'runs', [(sorted(p), e) for p, e in runs], file=sys.stderr); return None


if __name__ == '__main__':
    ids = [int(l) for l in sys.stdin if l.strip()]; B = hyp_lp.blocks(ids, 6); bad = 0
    for i in ids:
        try: err = verify(i, B[i])
        except (KeyError, TypeError, ValueError, IndexError, AssertionError) as e: err = f'{type(e).__name__}: {e}'
        if err: bad += 1; print(i, 'NOT verified:', err, file=sys.stderr)
        else: print(6, i, 'collapse', flush=True)
    sys.exit(bad > 0)
