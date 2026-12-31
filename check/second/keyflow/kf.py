"""kf.py -- my own (referee's) combinatorial library for the key-flow class.  Written from the text of the paper
(Sections 2, 6, 10, 14), not from the repository's programs.  The only program of the first set used is angdump4, to read the
labelling (circle numbers and disc sides) that the certificates refer to; every labelled arrangement read in this way is
validated against the list in arrangements/ with the separate canonical form of ../tools/tool.cpp (function validate).

A labelled arrangement LA: seq[c] = cyclic list of tokens (d, e) along circle c, run with its disc on the left;
e = 1 if c enters the disc of d there, 0 if it leaves it.  The crossing where c enters d is the crossing where d leaves c.
ins[(c, d)] for pairs that do not cross: 1 if c lies in the disc of d.
A key: string of 15 signs of the minors det[h_a, h_b, h_c, h_d], (a<b<c<d) lexicographic, h_c < 0 on the disc of c,
normalized so that the first sign is '+'.
"""
import itertools, subprocess, os, sys

SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]
WORK = SIX + '/check/work'; PROOFS = SIX + '/proofs'; FIRST = SIX + '/check/first'
HERE = os.path.dirname(os.path.abspath(__file__))
SUB = list(itertools.combinations(range(6), 4)); POS = {s: i for i, s in enumerate(SUB)}
PAIRS = list(itertools.combinations(range(6), 2)); TRI = list(itertools.combinations(range(6), 3))


def perm_sign(L):
    return -1 if sum(a > b for a, b in itertools.combinations(L, 2)) % 2 else 1


def norm(signs):
    """signs: list of +-1 (15) -> normalized key string"""
    f = signs[0]
    return ''.join('+' if s * f > 0 else '-' for s in signs)


def ksign(key, L):
    """sign of det[h_L0, .., h_L3] (L any order of 4 distinct circles) relative to the key (up to the global sign)"""
    return (1 if key[POS[tuple(sorted(L))]] == '+' else -1) * perm_sign(L)


def flipbit(key, S):
    k = list(key); i = POS[tuple(sorted(S))]; k[i] = '-' if k[i] == '+' else '+'
    return norm([1 if x == '+' else -1 for x in k])


class LA:
    __slots__ = ('seq', 'ins', 'n', '_faces')

    def __init__(s, seq, ins):
        s.seq = {c: list(L) for c, L in seq.items()}; s.ins = dict(ins); s.n = len(seq); s._faces = None

    def cross(s, c, d):
        return any(o == d for o, _ in s.seq[c])

    def crossing_pairs(s):
        return {(c, d) for c in range(s.n) for d in range(s.n) if c != d and s.cross(c, d)}

    def side(s, c, i, d):
        """1 if the edge i of c (from token i to token i+1) lies in the disc of d"""
        if d == c: raise ValueError
        if not s.cross(c, d): return s.ins[(c, d)]
        L = s.seq[c]; j = i
        while L[j % len(L)][0] != d: j -= 1
        return L[j % len(L)][1]

    def faces(s):
        """[(sides, [(c, i, f), ...])]: face on the left of the half-edges; f = 1 forward along c"""
        if s._faces is not None: return s._faces
        todo = {(c, i, f) for c, L in s.seq.items() for i in range(len(L)) for f in (0, 1)}
        out = []
        while todo:
            x = min(todo); F = []
            while x in todo:
                todo.remove(x); F.append(x); c, i, f = x; L = s.seq[c]
                k = (i + 1) % len(L) if f else i                 # the token at the end of the half-edge
                d, e = L[k]                                      # c enters (e=1) / leaves d there (forward sense)
                M = s.seq[d]; j = M.index((c, 1 - e))             # the same crossing on d: d leaves / enters c
                forward_on_d = (e != f)                          # forward c & c leaves d, or backward c & c enters d
                x = (d, j, 1) if forward_on_d else (d, (j - 1) % len(M), 0)
            assert x == F[0], 'face walk does not close'
            c, i, f = F[0]
            m = tuple(f if d == c else s.side(c, i, d) for d in range(s.n))
            for (b, j, g) in F:
                assert all((g if d == b else s.side(b, j, d)) == m[d] for d in range(s.n)), 'inconsistent sides'
            out.append((m, F))
        s._faces = out
        return out

    def tokens(s):
        """canonical tuple for comparison of labelled arrangements with the same labels"""
        out = []
        for c in range(s.n):
            L = s.seq[c]
            rots = [tuple(L[i:] + L[:i]) for i in range(len(L))] or [()]
            out.append(min(rots))
        return tuple(out), tuple(sorted(s.ins.items()))

    def connected(s):
        seen = {0}; st = [0]
        while st:
            c = st.pop()
            for d, _ in s.seq[c]:
                if d not in seen: seen.add(d); st.append(d)
        return len(seen) == s.n


def check_counts(A):
    """Euler: V - E + F = 2 with V = number of crossings, E = 2V"""
    V = sum(len(L) for L in A.seq.values()) // 2
    return len(A.faces()) == V + 2


# ------------------------------------------------------------------ reading the labelling of the repository

def read_angdump(ids):
    """{id: LA} from ./angdump4 6 (labels and discs of the repository)"""
    r = subprocess.run(['./angdump4', '6'], input=''.join(f'{i}\n' for i in ids), capture_output=True, text=True, check=True, cwd=WORK).stdout
    res = {}; cur = None
    for l in r.splitlines():
        p = l.split()
        if not p: continue
        if p[0] == 'A': cur = int(p[1]); C = {}; T = {}; X = {}; S = {}
        elif p[0] == 'C': C[int(p[1])] = [int(v) for v in p[2:]]
        elif p[0] == 'T': T[int(p[1]), int(p[2])] = int(p[4])
        elif p[0] == 'X': X[int(p[1])] = (int(p[2]), int(p[3]))
        elif p[0] == 'S': S[int(p[1]), int(p[2])] = int(p[3])
        elif p[0] == 'E':
            seq = {c: [((set(X[v]) - {c}).pop(), T[v, c]) for v in L] for c, L in C.items()}
            ins = {}
            for c, L in C.items():
                for d in range(6):
                    if d != c and not any(o == d for o, _ in seq[c]):
                        z = {S[v, d] for v in L}; assert len(z) == 1; ins[(c, d)] = z.pop()
            for v, (a, b) in X.items(): assert T[v, a] != T[v, b]
            res[cur] = LA(seq, ins)
    return res


def seqline(A):
    return '|'.join(' '.join(f'{d}{"E" if e else "L"}' for d, e in A.seq[c]) for c in range(A.n))


_codes = None
def arr_line(i):
    global _codes
    if _codes is None: _codes = open(WORK + '/data/arr_6.txt').read().split()
    return _codes[i]


def canon_of_codes(lines):
    p = subprocess.run([WORK + '/bin/tool', 'codes', '/dev/stdin', '6'], input=''.join(l + '\n' for l in lines), capture_output=True, text=True, check=True).stdout
    return [l.split()[0] for l in p.splitlines()]


def canon_of_LAs(As):
    inp = ''.join(f'{k};6;x;y;{seqline(A)}\n' for k, A in enumerate(As))
    p = subprocess.run([WORK + '/bin/tool', 'seqs', '/dev/stdin'], input=inp, capture_output=True, text=True, check=True).stdout
    return [l.split(';')[-1] for l in p.splitlines()]


def validate(D):
    """D = {id: LA}: True for each id whose LA has the canonical form of the code in arr_6.txt"""
    ids = sorted(D)
    a = canon_of_codes([arr_line(i) for i in ids]); b = canon_of_LAs([D[i] for i in ids])
    return {i: x == y for i, x, y in zip(ids, a, b)}


# ------------------------------------------------------------------ the changes of an arrangement

def flip(A, F):
    """the triangle F (three half-edges) is turned over: on each of its circles the two crossings at the ends of its edge change places"""
    seq = {c: list(L) for c, L in A.seq.items()}
    for c, i, _ in F:
        L = seq[c]; j = (i + 1) % len(L); L[i], L[j] = L[j], L[i]
    return LA(seq, A.ins)


def collapse(A, F):
    """the digon F of c and d disappears;  afterwards c lies on the side of d where its other edges are"""
    (c, i, _), (d, j, _) = F
    ins = dict(A.ins); ins[(c, d)] = 1 - A.side(c, i, d); ins[(d, c)] = 1 - A.side(d, j, c)
    seq = {x: [t for t in L if not ({x, t[0]} == {c, d})] for x, L in A.seq.items()}
    return LA(seq, ins)


def create(A, x, y):
    """c (half-edge x) and d (half-edge y) on one face begin to cross there: c bulges over the edge of d"""
    (c, i, _), (d, j, _) = x, y
    a = 1 - A.ins[(c, d)]; b = 1 - A.ins[(d, c)]                    # c enters d first iff c was outside d
    seq = {z: list(L) for z, L in A.seq.items()}
    seq[c][i + 1:i + 1] = [(d, a), (d, 1 - a)]
    seq[d][j + 1:j + 1] = [(c, b), (c, 1 - b)]
    ins = {k: v for k, v in A.ins.items() if set(k) != {c, d}}
    return LA(seq, ins)


def krupp(A, c, d, e):
    """all 8 combinations of sides of c, d, e occur among the faces"""
    return len({(m[c], m[d], m[e]) for m, _ in A.faces()}) == 8


# ------------------------------------------------------------------ pencils: events and ends (Section 14, my own reading)

def events(A, key, p):
    """pencil p = (a, b, D).  D = 0: Q + t h_a h_b, D = 1: Q - t h_a h_b (a <= b);  D = 2: h_b + t h_a, D = 3: h_b - t h_a (a != b).
    Returns (end, [(name, LA or None if not connected, key)]) with name = (kind, circles, sides of the face or None).
    end: True if the motion can come to its end without an event (necessary conditions of Lemma 'ends')."""
    a, b, D = p; Fs = A.faces(); sides = {m for m, _ in Fs}; X = A.crossing_pairs(); out = []
    if D < 2:
        def grows(m):                                # d/dt Q_t = +-h_a h_b;  h_c < 0 in the disc (m[c] = 1)
            prod = (1 if m[a] == m[b] else -1)       # sign of h_a h_b on the face
            dq = prod if D == 0 else -prod
            return dq < 0
        opp_pair = any(grows(m) and tuple(1 - v for v in m) in sides for m in sides)
        if a == b:
            if D == 0: end = all(tuple(1 - v if c == a else v for c, v in enumerate(m)) in sides for m in sides)
            else: end = opp_pair
        elif (a, b) in X: end = opp_pair
        else:
            # a, b do not cross: does the ball grow 'between' them (the side combination adjacent to both others)?
            two = {(m[a], m[b]) for m in sides}; assert len(two) == 3
            mid = [z for z in two if (1 - z[0], z[1]) in two and (z[0], 1 - z[1]) in two]; assert len(mid) == 1; mid = mid[0]
            mm = [0] * 6; mm[a], mm[b] = mid
            if grows(tuple(mm)): end = all((c, d) in X for c in range(6) for d in range(6) if c != d and c not in (a, b) and d not in (a, b))
            else: end = opp_pair
        ok = lambda E: a not in E and b not in E
        for m, F in Fs:
            cs = [x[0] for x in F]
            if len(F) == 3 and ok(cs):
                if (not grows(m)) == krupp(A, *cs):          # Krupp: the triple point is inside, needs the ball to shrink
                    out.append((('flip', tuple(sorted(cs)), m), flip(A, F), key))
            if len(F) == 2 and ok(cs) and not grows(m):
                out.append((('collapse', tuple(sorted(cs)), m), collapse(A, F), key))
            if grows(m):
                for x, y in itertools.combinations(F, 2):
                    if x[0] != y[0] and (x[0], y[0]) not in X and ok((x[0], y[0])):
                        out.append((('create', tuple(sorted((x[0], y[0]))), m), create(A, x, y), key))
    else:
        s = 1 if D == 2 else -1
        def into(m):                                   # does b move into the face?  h_b(t) = h_b + s t h_a
            dh = s * (-1 if m[a] else 1)              # sign of d/dt h_b(t) on the face (h_a < 0 iff m[a] = 1)
            grows_b = dh < 0                           # h_b decreases: the disc of b grows there
            return (m[b] == 0 and grows_b) or (m[b] == 1 and not grows_b)
        between = lambda m: (m[a] != m[b]) == (D == 2)  # h_b / h_a < 0 (D=2) or > 0 (D=3): swept by b
        end = all(sum(1 for x in F if x[0] == b) == 1 and sum(1 for x in F if x[0] == a) == 1 for m, F in Fs if between(m))
        for R in itertools.combinations([c for c in range(6) if c not in (a, b)], 3):
            # [b R] + s t [a R] has a root t > 0 iff the two minors have opposite signs (times s)
            if ksign(key, (b,) + R) * ksign(key, (a,) + R) * s < 0:
                S = tuple(sorted((b,) + R))
                out.append((('minor', S, None), A, flipbit(key, S)))
        ok = lambda E: b in E and a not in E
        for m, F in Fs:
            cs = [x[0] for x in F]
            if not into(m): continue
            if len(F) == 3 and ok(cs): out.append((('flip', tuple(sorted(cs)), m), flip(A, F), key))
            if len(F) == 2 and ok(cs): out.append((('collapse', tuple(sorted(cs)), m), collapse(A, F), key))
            for x, y in itertools.combinations(F, 2):
                if x[0] != y[0] and (x[0], y[0]) not in X and ok((x[0], y[0])):
                    out.append((('create', tuple(sorted((x[0], y[0]))), m), create(A, x, y), key))
    return end, [(n, B if B.connected() else None, q) for n, B, q in out]


# ------------------------------------------------------------------ isomorphisms of labelled arrangements, keys

def transform(A, P, O, mirror):
    """the labelled arrangement A after relabelling c -> P[c], disc of c swapped if O[c] = -1, mirror image if mirror"""
    seq = {}; ins = {}
    for c in range(A.n):
        rev = mirror ^ (O[c] == -1)
        L = A.seq[c][::-1] if rev else A.seq[c]
        seq[P[c]] = [(P[d], (1 - e) if (rev ^ (O[d] == -1)) else e) for d, e in L]
    for (c, d), v in A.ins.items():
        ins[(P[c], P[d])] = v if O[d] == 1 else 1 - v
    return LA(seq, ins)


def isos(A, B):
    """all (P, O, mirror) with transform(A, P, O, mirror) == B (same tokens)"""
    tB = B.tokens(); out = []
    if sorted(len(L) for L in A.seq.values()) != sorted(len(L) for L in B.seq.values()): return out
    # candidates: P must preserve the number of crossings of each circle and the crossing graph
    deg = lambda X, c: len(X.seq[c])
    cand = [[d for d in range(6) if deg(A, c) == deg(B, d)] for c in range(6)]
    XA = A.crossing_pairs(); XB = B.crossing_pairs()
    for P in itertools.product(*cand):
        if len(set(P)) < 6: continue
        if any(((P[c], P[d]) in XB) != ((c, d) in XA) for c in range(6) for d in range(6) if c != d): continue
        for O in itertools.product((1, -1), repeat=6):
            for mirror in (False, True):
                if transform(A, P, O, mirror).tokens() == tB: out.append((P, O, mirror))
    return out


def carry(key, P, O):
    """key of the image drawing: h'_{P c} = O_c h_c"""
    r = [0] * 15
    for i, S in enumerate(SUB):
        L = [P[c] for c in S]; s = perm_sign(L)
        for c in S: s *= O[c]
        r[POS[tuple(sorted(L))]] = (1 if key[i] == '+' else -1) * s
    return norm(r)
