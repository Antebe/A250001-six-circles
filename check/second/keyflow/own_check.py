"""own_check.py -- the referee's own checker of the key-flow certificates (certs/keyflow/<id>.json.gz).

Own code (written from the paper): the labelled arrangements (kf.py, validated against arr_6.txt), the keys of an arrangement
(keys.py + orient.py: chirotope, sectors of the lines, future signs of the inner triple points, orientation lemma), the events
and ends of all pencils (kf.events, own_can_end), isomorphisms and the transport of keys, the chain steps (own_step) with my
own witnesses for 'one event alone' (alone), the trees of degen (own_dstep: resolutions, lists, refusals, ends incl. flat
circles), the matching of the last state with the lemma (same), the order of the nodes and the citations ('map' only for
arrangements of stage 1, i.e. in a class list other than keyflow).
Taken from the repository (delegated, NOT re-implemented here):
  box nodes                    tanverify.part on certs/keyflow/nodes/*   (tangent-length certificates)
  final states of chains       fivept.proved(lemma)                       (the five proofs; their identities are re-expanded in fivept_check.py)
  final states of trees        touchpt.proved(n) and its sample test      (charts, facts, posit trees)
  algebra of the tree states   degen.free, degen.Way(...).single, degen.follow, degen.fresh  (samples modulo a prime)
usage: own_check.py [ids]   ->  out/own_check.json"""
import sys, os, json, gzip, itertools, random, time, functools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kf, keys as KS, orient
from flint import fmpz_mat

HERE = kf.HERE; REPO = kf.REPO; CERT = os.environ.get('KF_CERTDIR', kf.REPO + '/certs/keyflow')
os.chdir(kf.SRC); sys.path[:0] = [kf.SRC, kf.SRC + '/work_qlp']


class Bad(Exception): pass


# ------------------------------------------------------------------ lists
def ids_of(f): return {int(l.split()[1]) for l in open(f'{REPO}/data/{f}') if l.strip()}
CLASS_FILES = ['inherit_6.txt', 'flow_nonreal_6.txt', 'angle_nonreal_6.txt', 'lorentz_nonreal_6.txt', 'hyp_nonreal_6.txt', 'qlp_nonreal_6.txt',
               'prod_nonreal_6.txt', 'collapse_nonreal_6.txt', 'tangent_nonreal_6.txt']
STAGE1 = set().union(*(ids_of(f) for f in CLASS_FILES))
KEYFLOW = ids_of('keyflow_nonreal_6.txt')
DRAWN = {int(l.split()[0]) for l in open(f'{REPO}/data/verified_6.txt') if l.strip()}
CONF = {int(l.split()[-1]) for l in open(kf.ROOT + '/independent-check/results/my_confirmed.txt') if l.strip()}
assert not (STAGE1 & KEYFLOW) and not (STAGE1 & DRAWN)

_LA = {}
def LA(i):
    if i not in _LA:
        D = kf.read_angdump([i]); v = kf.validate(D)
        if not v[i]: raise Bad(f'labelling of {i} does not match arr_6.txt')
        _LA[i] = D[i]
    return _LA[i]

BOX_DONE = set()
if os.environ.get('KF_BOX_DONE'):
    for _i in KEYFLOW:
        for _n in json.load(gzip.open(f'{REPO}/certs/keyflow/{_i}.json.gz', 'rt'))['nodes']:
            if _n['why'] == 'box': BOX_DONE.add((_n['map'], _n['key']))

_KEYS = {}
def keys_of(i):
    if i not in _KEYS: _KEYS[i] = KS.keys_of(LA(i), orient=lambda A, k: orient.ok(A, k, {'A': 1, 'B': 1}))
    return _KEYS[i]


# ------------------------------------------------------------------ isomorphisms (faster version of kf.isos)
def cyc_eq(a, b):
    if len(a) != len(b): return False
    if not a: return True
    s = a + a
    return any(s[k:k + len(b)] == b for k in range(len(a)))

def isos(A, B):
    if sorted(len(L) for L in A.seq.values()) != sorted(len(L) for L in B.seq.values()): return []
    XA, XB = A.crossing_pairs(), B.crossing_pairs(); tB = B.tokens(); out = []
    cand = [[d for d in range(6) if len(A.seq[c]) == len(B.seq[d])] for c in range(6)]
    for P in itertools.product(*cand):
        if len(set(P)) < 6: continue
        if any(((P[c], P[d]) in XB) != ((c, d) in XA) for c in range(6) for d in range(c + 1, 6)): continue
        for mirror in (False, True):
            opts = []
            for c in range(6):
                labs = [P[d] for d, _ in A.seq[c]]; tgt = [d for d, _ in B.seq[P[c]]]
                o = [s for s in (1, -1) if cyc_eq(labs[::-1] if (mirror ^ (s == -1)) else labs, tgt)]
                if not o: break
                opts.append(o)
            else:
                for O in itertools.product(*opts):
                    if kf.transform(A, P, O, mirror).tokens() == tB: out.append((P, O, mirror))
    return out

def map_name(nm, P, O):
    z, m = nm
    return (tuple(sorted(P[c] for c in z)), tuple(m[[c for c in range(6) if P[c] == d][0]] if O[[c for c in range(6) if P[c] == d][0]] == 1 else 1 - m[[c for c in range(6) if P[c] == d][0]] for d in range(6)))


# ------------------------------------------------------------------ the rule
def leads_dead(A2, q, cands, dead, gone):
    """does the arrangement A2 with key q (labels of B) belong to a dead node or a map of stage 1 among the candidates?"""
    if A2 is None: return False
    for C in cands:
        x = isos(A2, LA(C))
        if x:
            return C in gone or any((C, kf.carry(q, P, O)) in dead for P, O, _ in x)
    return False


def check_rule(B, k, p, to, dead, gone):
    a, b, D = p
    if not (0 <= a < 6 and 0 <= b < 6 and D in (0, 1, 2, 3) and (a <= b if D < 2 else a != b)): raise Bad('pencil')
    end, L = kf.events(LA(B), k, p)
    if end: raise Bad(f'rule {B} {k} {p}: the motion can end without an event')
    for n, A2, q in L:
        if A2 is None: raise Bad(f'rule {B} {k} {p}: not connected after {n}')
        if not leads_dead(A2, q, [B] + to, dead, gone): raise Bad(f'rule {B} {k} {p}: {n} does not lead to a dead node')


# ------------------------------------------------------------------ states: faces, resolutions, ends
def face_name(m, F): return (tuple(sorted(x[0] for x in F)), tuple(m))

def special(A, Z, W, strict=True):
    """{name: face} for the triangles Z and digons W of A; None if two of them have a common vertex (impossible state)"""
    T = {}
    for m, F in A.faces():
        nm = face_name(m, F)
        if (nm in Z and len(F) == 3) or (nm in W and len(F) == 2):
            if nm in T: raise Bad(f'two faces {nm}')
            T[nm] = F
    if set(T) != set(Z) | set(W): raise Bad('a face of the state is missing')
    if len({z for z, _ in T}) != len(T): raise Bad('two faces of the state with the same circles')
    verts = []
    for F in T.values():
        for c, i, _ in F:
            L = A.seq[c]
            for s in (0, 1):
                d, e = L[(i + s) % len(L)]
                verts.append((min(c, d), max(c, d), e if c < d else 1 - e))
    if any(verts.count(v) != 2 for v in verts): return None
    if any(set(w) <= set(z) for w, _ in W for z, _ in Z): return None
    return T


def cells(A, T):
    """the cells of the degenerate position: (sides, number of edges of each circle) for the faces of A that are not special;
    edges of special faces are removed, and at a digon w = {c, d} the two arcs of d beside the edge of c are one arc"""
    own = {(c, i) for F in T.values() for c, i, _ in F}
    dig = {(c, i): (set(w) - {c}).pop() for (w, _), F in T.items() if len(F) == 2 for c, i, _ in F}
    out = []
    for m, F in A.faces():
        if face_name(m, F) in T and len(F) == len(face_name(m, F)[0]): continue
        n = [sum(1 for c, i, _ in F if c == e and (c, i) not in own) - sum(1 for c, i, _ in F if dig.get((c, i)) == e) for e in range(6)]
        assert min(n) >= 0
        out.append((m, n))
    return out


FLAT = []
def grows(m, a, b, D):
    prod = 1 if m[a] == m[b] else -1
    return (prod if D == 0 else -prod) < 0


def own_can_end(A, T, W, p, Zflag):
    """can the motion of the degenerate position end without an event?  (my reading of Lemma ends and of 14.2/14.3)"""
    a, b, D = p; C = cells(A, T); sides = {m for m, _ in C}
    Wp = {frozenset(w) for w, _ in W}
    X = {(c, d) for c, d in A.crossing_pairs() if frozenset((c, d)) not in Wp}       # cross, not only touch
    if D < 2 and a != b:
        for c in range(6):
            if frozenset((a, c)) in Wp and frozenset((b, c)) in Wp:
                FLAT.append((p, c))
                if flat_end(A, T, W, p, c, sides): return True
    if D < 2:
        opp = any(grows(m, a, b, D) and tuple(1 - v for v in m) in sides for m in sides)
        if a == b:
            if D == 1: return opp
            if Zflag: return True                                                     # Q + t h_a^2 is not used for states
            return all(tuple(1 - v if c == a else v for c, v in enumerate(m)) in sides for m in sides)
        if (a, b) in X: return opp
        two = {(m[a], m[b]) for m in sides}
        if len(two) != 3: raise Bad('sides of two circles that do not cross')
        mid = [z for z in two if (1 - z[0], z[1]) in two and (z[0], 1 - z[1]) in two][0]
        mm = [0] * 6; mm[a], mm[b] = mid
        if grows(tuple(mm), a, b, D): return all((c, d) in X for c in range(6) for d in range(6) if c != d and c not in (a, b) and d not in (a, b))
        return opp
    between = lambda m: (m[a] != m[b]) == (D == 2)
    return all(n[b] == 1 and n[a] <= 1 for m, n in C if between(m))


def flat_end(A, T, W, p, c, sides):
    """c touches a at T and b at T' and the sphere changes: c may become the double segment T T' (degen.py, 6.).
    Necessary conditions (as I derive them):  the ball shrinks on the disc side of c;  the order of the crossings on c is
    a a d1 .. dm b b dm .. d1;  there is a cell K with ball growing, on the other side of c, whose sides for the circles crossing
    the segment are those of the points of the line beyond T', and whose opposite (except c) is a cell too."""
    a, b, D = p
    if any(c in w and not ({a, b} & set(w)) for w, _ in W): raise Bad('a third circle touches a flat circle')
    L = A.seq[c]; n = len(L)
    # the digon edges of c at the two contacts
    ia = [i for (w, _), F in T.items() if set(w) == {a, c} for d, i, _ in F if d == c]
    ib = [i for (w, _), F in T.items() if set(w) == {b, c} for d, i, _ in F if d == c]
    if len(ia) != 1 or len(ib) != 1: raise Bad('flat circle: digons')
    i, j = ia[0], ib[0]; j = (j - i) % n
    o = [L[(i + s) % n][0] for s in range(n)]
    if not (o[0] == o[1] == a and o[j] == o[(j + 1) % n] == b): raise Bad('flat circle: order')
    u, v = A.side(c, (i + 1) % n, a), A.side(c, (i + 1) % n, b)
    end = {a: u, b: 1 - v}
    for s in range(2, j): d, e = L[(i + s) % n]; end[d] = e
    if (u == v) != (D == 0) or o[2:j] != o[j + 2:][::-1]: return False
    outside = {A.side(d, k, c) for d in range(6) if d != c for k in range(len(A.seq[d])) if any(A.seq[d][x][0] != c for x in (k, (k + 1) % len(A.seq[d])))}
    return any(grows(m, a, b, D) and outside <= {m[c]} and all(m[d] == e for d, e in end.items()) and
               tuple(v if e == c else 1 - v for e, v in enumerate(m)) in sides for m in sides)


def resolutions(A, T, W):
    """[(subset, arrangement)]: triangles of Z turned over, digons of W removed"""
    tri = sorted(z for z in T if len(T[z]) == 3); dig = sorted(w for w in T if len(T[w]) == 2)
    out = []
    for n in range(len(tri) + 1):
        for s in itertools.combinations(tri, n):
            B = A
            for z in s:
                F = [F for m, F in B.faces() if face_name(m, F) == z]; B = kf.flip(B, F[0])
            for k in range(len(dig) + 1):
                for u in itertools.combinations(dig, k):
                    Cc = B
                    for w in u:
                        F = [F for m, F in Cc.faces() if face_name(m, F) == w and len(F) == 2]; Cc = kf.collapse(Cc, F[0])
                    out.append((s + u, Cc))
    return out


# ------------------------------------------------------------------ witnesses: one event alone (my own version)
def cof(a, b, c): return KS.cof3(a, b, c)
MON = list(itertools.combinations_with_replacement(range(4), 2))
def qrow(X, Y): return [X[i] * Y[j] + X[j] * Y[i] for i, j in MON]      # 2 Q(X, Y) = row . q (q_ii on the diagonal, q_ij beside)
def qval(q, X, Y): return sum(c * r for c, r in zip(q, qrow(X, Y)))
def kernel(R):
    N, r = fmpz_mat(R).nullspace(); return [[int(N[i, j]) for i in range(10)] for j in range(r)]
def lbasis(g, h):
    E = [[int(i == j) for j in range(4)] for i in range(4)]
    vs = [v for v in (cof(g, h, e) for e in E) if any(v)]
    for w in vs[1:]:
        if any(vs[0][p] * w[q] - vs[0][q] * w[p] for p in range(4) for q in range(4)): return vs[0], w
def pbasis(g):
    E = [[int(i == j) for j in range(4)] for i in range(4)]
    vs = [cof(g, E[i], E[j]) for i, j in itertools.combinations(range(4), 2)]
    for T in itertools.combinations(vs, 3):
        if fmpz_mat(list(T)).rank() == 3: return list(T)
def gramdet(q, B): return fmpz_mat([[qval(q, x, y) for y in B] for x in B]).det()


@functools.lru_cache(None)
def alone(Z, kind, S, tries=40):
    """is there an integer position on the set of the event (kind, S) over the triple points Z with no other event?"""
    rnd = random.Random(f'{sorted(Z)}{kind}{S}'); I = lambda n=12: rnd.randint(-n, n)
    for _ in range(tries):
        H = [[I() for _ in range(4)] for _ in range(6)]
        if kind == 'minor':
            m = [I(4) or 1 for _ in range(3)]; H[S[3]] = [sum(u * H[c][t] for u, c in zip(m, S[:3])) for t in range(4)]
        if any((KS.det4([H[c] for c in s]) == 0) != (kind == 'minor' and tuple(s) == tuple(S)) for s in kf.SUB): continue
        X = {t: cof(*[H[c] for c in t]) for t in kf.TRI}
        Wt = sorted(Z) + ([S] if kind == 'flip' else [])
        if Z and fmpz_mat([X[z] for z in sorted(Z)]).rank() != len(Z): continue
        R = [qrow(X[z], X[z]) for z in Wt]
        if kind == 'pair':
            P0, U = lbasis(H[S[0]], H[S[1]]); k = I(6); Tp = [p + k * u for p, u in zip(P0, U)]
            if R:
                N = kernel(R)
                if fmpz_mat([[qval(q, *y) for y in ((P0, P0), (P0, U), (U, U))] for q in N]).rank() != 3: continue
            Up = U if fmpz_mat([Tp, U]).rank() == 2 else P0
            R = R + [qrow(Tp, Tp), qrow(Tp, Up)]
        if kind == 'touch':
            z = [z for z in Z if set(S) <= set(z)][0]
            Y = next(Y for Y in lbasis(H[S[0]], H[S[1]]) if fmpz_mat([X[z], Y]).rank() == 2)
            R = R + [qrow(X[z], Y)]
        N = kernel(R) if R else [[int(i == j) for i in range(10)] for j in range(10)]
        if len(N) != 10 - len(R): continue
        co = [I(7) for _ in N]; q = [sum(c * v[t] for c, v in zip(co, N)) for t in range(10)]
        E = [[int(i == j) for j in range(4)] for i in range(4)]
        if gramdet(q, E) == 0: continue
        if any(qval(q, X[t], X[t]) == 0 for t in kf.TRI if t not in Wt): continue
        if any((gramdet(q, lbasis(H[c], H[d])) == 0) != (kind in ('pair', 'touch') and (c, d) == tuple(S)) for c, d in kf.PAIRS): continue
        if any(gramdet(q, pbasis(H[c])) == 0 for c in range(6)): continue
        return True
    return False


# ------------------------------------------------------------------ chains
def own_step(A, k, Z, p, nxt, dead_fn):
    a, b, D = p
    if not (0 <= a < 6 and 0 <= b < 6 and D in (0, 1, 2, 3) and (a <= b if D < 2 else a != b)): raise Bad('pencil')
    if not all((a in z or b in z) if D < 2 else (b not in z or a in z) for z, _ in Z): raise Bad('the pencil does not keep the triple points')
    if len(Z) > 4: raise Bad('too many triple points')
    T = special(A, Z, frozenset())
    if T is None: raise Bad('triangles with a common vertex')
    zs = {z for z, _ in Z}
    if own_can_end(A, T, (), p, bool(Z)): raise Bad('the motion can end without an event')
    lists = []
    for s, Bres in resolutions(A, T, ()):
        _, L = kf.events(Bres, k, p); E = {}
        for n, A2, q in L: E.setdefault((n[0], n[1], n[2]), []).append((A2, q))
        for kind, c, _ in E:
            if kind == 'minor' and any(set(z) <= set(c) for z in zs): raise Bad('four circles through one point')
            if kind == 'collapse' and any(set(c) <= set(z) for z in zs): raise Bad('two circles of a triple point can touch')
        lists.append(E)
    names = set.intersection(*(set(E) for E in lists))
    twice = {c for c in kf.PAIRS if sum(set(c) <= set(z) for z in zs) > 1}
    nxt = (nxt[0], tuple(nxt[1]), tuple(nxt[2]) if nxt[0] == 'flip' else None)
    if nxt not in names: raise Bad('the next event is not possible')
    for c in kf.PAIRS:
        if sum(set(c) <= set(z) for z in zs) == 1 and not alone(frozenset(zs), 'touch', c): raise Bad(f'no witness for a touch {c}')
    for x in set.union(*(set(E) for E in lists)):
        if x[0] == 'flip' and x[1] in zs: raise Bad('a triple point is turned over')
        if x[0] == 'flip' and any(set(c) <= set(x[1]) for c in twice):
            if x == nxt: raise Bad('three triple points on a line')
            continue
        if zs and not alone(frozenset(zs), 'pair' if x[0] in ('collapse', 'create') else x[0], x[1]): raise Bad(f'no witness for {x}')
        if x in names and x != nxt and not any(all(dead_fn(*y) for y in E[x]) for E in lists): raise Bad(f'{x} does not lead to a dead node')
    if nxt[0] == 'minor':
        (_, q), = lists[0][nxt]; return A, q, Z
    special(A, Z | {(nxt[1], nxt[2])}, frozenset())
    if special(A, Z | {(nxt[1], nxt[2])}, frozenset()) is None: raise Bad('the new triangle has a common vertex with the state')
    return A, k, Z | {(nxt[1], nxt[2])}


def same_state(A, k, Z, W, B, q, Y, U):
    """is (A, k, Z, W) the state (B, q, Y, U) after a renumbering, with some triangles of Z turned over?  -> (P, O) or None"""
    T = special(A, Z, W)
    if T is None or special(B, Y, U) is None: raise Bad('faces with a common vertex')
    if (len(Z), len(W)) != (len(Y), len(U)): return None
    for n in range(len(Z) + 1):
        for s in itertools.combinations(sorted(Z), n):
            C = A
            for z in s:
                F = [F for m, F in C.faces() if face_name(m, F) == z]; C = kf.flip(C, F[0])
            Zs = {(z, tuple(1 - v if (c in z and (z, m) in s) else v for c, v in enumerate(m))) for z, m in Z}
            for P, O, _ in isos(C, B):
                if kf.carry(k, P, O) != q: continue
                if {map_name(x, P, O) for x in Zs} == set(Y) and {map_name(x, P, O) for x in W} == set(U): return P, O
    return None


def check_limit(B, k, node, dead_fn):
    import fivept
    A, kk, Z = LA(B), k, frozenset()
    for s in node['steps']: A, kk, Z = own_step(A, kk, Z, tuple(s['pencil']), s['next'], dead_fn)
    LB, lk, LZ = fivept.proved(node['lemma'])               # delegated: the proof of the final state
    # the lemma's state in my labelled form (same map, same labels: read again with my reader)
    lm = LA(node['lemma'])
    Y = frozenset((tuple(z), tuple(m)) for z, m in LZ)
    if same_state(A, kk, Z, frozenset(), lm, lk, Y, frozenset()) is None: raise Bad('the last state is not the one of the lemma')


# ------------------------------------------------------------------ trees (degen)
def own_dstep(A, k, Z, W, P, p, dead_fn):
    import degen
    a, b, D = p; z3 = {z for z, _ in Z}; w2 = {w for w, _ in W}
    if not (0 <= a < 6 and 0 <= b < 6 and D in (0, 1, 2, 3) and (a <= b if D < 2 else a != b)): raise Bad('pencil')
    if D < 2:
        if not all(a in z or b in z for z in z3 | w2): raise Bad('the pencil does not keep the state')
    else:
        if not all(b not in z or a in z for z in z3): raise Bad('the pencil does not keep the state')
        if any(b in w and set(w) != {a, b} for w in w2): raise Bad('the pencil does not keep the state')
    T = special(A, Z, W)
    if T is None: raise Bad('faces with a common vertex')
    if not all(degen.free(q, z3, w2)[0] for q in P): raise Bad('the conditions are not independent')       # delegated algebra
    for q in P: degen.Way(q, z3, w2, p).single()                                                          # delegated algebra
    Wp = {frozenset(w) for w in w2}
    X = {(c, d) for c, d in A.crossing_pairs() if frozenset((c, d)) not in Wp}
    if any(not any((c, d) in X for d in range(6)) for c in range(6)): raise Bad('a circle that crosses no other one')
    if own_can_end(A, T, W, p, bool(T)): raise Bad('the motion can end without an event')
    lists = []; pairs = lambda c: sum(set(c) <= set(z) for z in z3)
    for s, Bres in resolutions(A, T, W):
        if not Bres.connected(): raise Bad('a resolution that is not connected')
        _, L = kf.events(Bres, k, p); E = {}
        for n, A2, q in L: E.setdefault((n[0], n[1], n[2]), []).append((A2, q))
        for kind, c, _ in E:
            if kind == 'minor' and any(set(z) <= set(c) for z in z3): raise Bad('four circles through one point')
            if kind == 'collapse' and pairs(c): raise Bad('two circles of a triple point can touch')
            if kind == 'flip' and D > 1 and any(set(w) <= set(c) for w in w2): raise Bad('a circle can pass a point of contact')
            if (kind == 'flip' and c in z3) or (kind in ('collapse', 'create') and c in w2): raise Bad('an event of the state itself')
        lists.append(E)
    names = set.intersection(*(set(E) for E in lists)); out = {}
    for x in sorted(set.union(*(set(E) for E in lists)), key=repr):
        kind, c, m = x
        if kind == 'flip' and any(set(w) <= set(c) for w in w2): continue
        if kind == 'flip' and any(pairs(d) > 1 for d in itertools.combinations(c, 2)): continue
        if x not in names or any(all(dead_fn(*y) for y in E[x]) for E in lists): continue
        if len(lists[0][x]) != 1: raise Bad(f'{x} is not unique')
        (C, q), = lists[0][x]
        if kind == 'minor': new = (A, q, Z, W)
        elif kind == 'flip': new = (A, k, Z | {(c, m)}, W)
        elif kind == 'collapse': new = (A, k, Z, W | {(c, m)})
        else:
            if C is None: raise Bad('creation without an arrangement')
            new = (C, k, Z, W | {(c, tuple(1 - v if d in c else v for d, v in enumerate(m)))})
        if special(new[0], new[2], new[3]) is not None:
            out[x] = new + ((P if kind == 'minor' else degen.follow(P, z3, w2, p, ('flip' if kind == 'flip' else 'pair', c))),)
    return out


def own_drop(A, k, Z, W, P, c, turn):
    import degen
    if not all(degen.free(q, {z for z, _ in Z}, {w for w, _ in W})[1] for q in P): raise Bad('dependent conditions')
    T = special(A, Z, W)
    if T is None: raise Bad('faces with a common vertex')
    y = [y for y in Z | W if y[0] == tuple(c)]
    if len(y) != 1: raise Bad('drop')
    y = y[0]
    if turn:
        F = [F for m, F in A.faces() if face_name(m, F) == y and len(F) == len(y[0])][0]
        A = kf.flip(A, F) if y in Z else kf.collapse(A, F)
    if not A.connected(): raise Bad('not connected')
    Z2, W2 = Z - {y}, W - {y}
    return A, k, Z2, W2, [degen.fresh({z for z, _ in Z2}, {w for w, _ in W2})]


def check_tree(S, tree, dead_fn, used):
    import touchpt
    A, k, Z, W, P = S
    if 'lemma' in tree:
        R, test = touchpt.proved(tree['lemma'])                 # delegated: the proof of the final state and its sample test
        RA, Rk, RZ, RW = R
        lm = LA(int(touchpt.load(tree['lemma'])['map']))
        m = same_state(A, k, Z, W, lm, Rk, RZ, RW)
        if not m: raise Bad('the last state is not the one of the lemma')
        Pm, Om = m
        for H, q in P: test(([H[list(Pm).index(c)] for c in range(6)], q))
        used.add(tree['lemma'])
    elif 'drop' in tree:
        check_tree(own_drop(A, k, Z, W, P, tuple(tree['drop']), tree['turn']), tree['then'], dead_fn, used)
    else:
        new = own_dstep(A, k, Z, W, P, tuple(tree['pencil']), dead_fn)
        have = {(kind, tuple(c), None if m is None else tuple(m)): t for kind, c, m, t in tree['next']}
        for x, R in new.items():
            if x not in have: raise Bad(f'{x} is not excluded')
            check_tree(R, have[x], dead_fn, used)


# ------------------------------------------------------------------ a file
def check_file(i):
    D = json.load(gzip.open(f'{CERT}/{i}.json.gz', 'rt'))
    if D.get('id') != i or D.get('class') != 'keyflow': raise Bad('id / class')
    dead = set(); gone = set(); info = {'map': [], 'box': 0, 'none': 0, 'rule': 0, 'limit': 0, 'degen': 0, 'lemmas': set(), 'fivept': set()}
    for n in D['nodes']:
        B, k, why = n['map'], n['key'], n['why']
        if len(k) != 15 or kf.norm([1 if x == '+' else -1 for x in k]) != k: raise Bad('key')
        to = n.get('to', [])
        dfn = lambda A2, q, to=to, B=B: leads_dead(A2, q, [B] + to, dead, gone)
        if why == 'map':
            if B not in STAGE1 or B in KEYFLOW or B in DRAWN: raise Bad(f'map {B} is not excluded in stage 1')
            gone.add(B); info['map'].append(B); continue
        if why == 'none':
            if k in keys_of(B): raise Bad(f'{B} can have the key {k}')
            info['none'] += 1
        elif why == 'box':
            import hyp_lp, subdiv, tanverify as TV
            subdiv.VSPLIT = 0
            N = json.load(gzip.open(f'{CERT}/nodes/{B}_{k}.json.gz', 'rt'))
            if N['map'] != B or N['key'] != k: raise Bad('node file')
            if os.environ.get('KF_BOX_DONE') and (B, k) in BOX_DONE: info['box'] += 1; dead.add((B, k)); continue   # verified in the run on the 35 files
            BL = hyp_lp.blocks([B], 6)
            for q in N['parts']:
                err, r = TV.part(BL[B], q['perm'], q['cases'])
                if err: raise Bad(f'box {B} {k}: {err}')
                if {''.join('+' if v == x[0] else '-' for v in x): v for x, v in r.items()}.get(k): break
            else: raise Bad(f'box {B} {k} not refuted')
            info['box'] += 1
        elif why == 'rule':
            check_rule(B, k, tuple(n['pencil']), to, dead, gone); info['rule'] += 1
        elif why == 'limit':
            check_limit(B, k, n, dfn); info['limit'] += 1; info['fivept'].add(n['lemma'])
        elif why == 'degen':
            import degen
            check_tree((LA(B), k, frozenset(), frozenset(), [degen.fresh(set(), set())]), n['tree'], dfn, info['lemmas']); info['degen'] += 1
        else: raise Bad('reason')
        dead.add((B, k))
    K = keys_of(i)
    if not K: raise Bad('no keys')
    miss = [k for k in K if (i, k) not in dead]
    if miss: raise Bad(f'keys not dead: {miss}')
    info['lemmas'] = sorted(info['lemmas']); info['fivept'] = sorted(info['fivept'])
    info['map_unconfirmed'] = sorted(set(info['map']) - CONF); info['map'] = sorted(set(info['map']))
    return info


if __name__ == '__main__':
    ids = [int(x) for x in sys.argv[1:]] or sorted(KEYFLOW)
    res = {}
    if os.path.exists(HERE + '/out/own_check.json'): res = json.load(open(HERE + '/out/own_check.json'))
    for i in ids:
        t = time.time()
        try: info = check_file(i); res[str(i)] = {'ok': True, **info}; print(i, 'OK', info, f'{time.time() - t:.0f}s', flush=True)
        except Exception as e:
            import traceback; res[str(i)] = {'ok': False, 'err': f'{type(e).__name__}: {e}'}; print(i, 'FAIL', type(e).__name__, e, f'{time.time() - t:.0f}s', flush=True)
        json.dump(res, open(HERE + '/out/own_check.json', 'w'), indent=1, default=str)
