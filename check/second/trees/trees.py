"""trees.py -- the second referee's checker of the 60 tree nodes ("why": "degen") of proofs/keyflow.

state logic: states.py (mine; kf.py of the first referee for labelled arrangements and the list of events of one drawing);
algebra: alg.py (mine);  final states: chart.py (mine).  No import from the repository; only its data files are read.

usage: trees.py p PRIME SEED OUT [ids]     samples modulo PRIME, from random numbers at the root, followed through every event
       trees.py q SEED OUT [ids]           rational samples: at every state a new random rational point of its component
       CERTDIR=folder: another folder of certificates (for damaged copies);  ALLBRANCHES=1: every branch of the file, not only the needed ones
A node is confirmed if every branch of its tree is; the nodes before it in the file are taken as dead (their reasons are not checked here)."""
import sys, os, json, gzip, time, random, glob, itertools
import alg, states as S, chart
from alg import GF, QField, Path

HERE = os.path.dirname(os.path.abspath(__file__)); CERT = os.environ.get('CERTDIR', S.PROOFS + '/keyflow'); TOUCH = S.PROOFS + '/keyflow/touchpt'
ALL = bool(os.environ.get('ALLBRANCHES'))                                                    # follow every branch of the file, also where the event is dead
Bad = (alg.Refuse, S.Refuse); EMPTY = frozenset()
_la, _chart = {}, {}


def LA(i):
    if i not in _la:
        D = S.kf.read_angdump([i])
        if not S.kf.validate(D)[i]: raise S.Refuse(f'labelling of {i}')
        _la[i] = D[i]
    return _la[i]


def lemma(n):
    """(chart, state) of the final state n"""
    if n not in _chart:
        d = chart.load(n, TOUCH); t = lambda L: frozenset((tuple(z), tuple(m)) for z, m in L); _chart[n] = chart.Chart(d), (LA(d['map']), d['key'], t(d['Z']), t(d['W']))
    return _chart[n]


class Node:
    """the check of one tree; engine: Mod or Rat, see below"""
    def __init__(s, engine, dead, gone, to, log):
        s.eng, s.deadset, s.gone, s.to, s.log = engine, dead, gone, to, log; s.memo = {}

    def dead(s, C, q):
        key = C.tokens(), q
        if key not in s.memo:
            s.memo[key] = False
            for m in s.to:
                L = S.isos(C, LA(m))
                if L: s.memo[key] = m in s.gone or any((m, S.kf.carry(q, P, O)) in s.deadset for P, O, _ in L); break
        return s.memo[key]

    def check(s, st, comp, tree, path=()):
        """st = (A, key, Z, W);  comp: what the engine knows about the component M"""
        A, k, Z, W = st; z3 = {z for z, _ in Z}; w2 = {w for w, _ in W}; rec = {'path': path, 'Z': sorted(z3), 'W': sorted(w2)}; s.log.append(rec)
        if 'lemma' in tree:
            n = tree['lemma']; C, R = lemma(n); m = S.match_state(st, R)
            if not m: raise S.Refuse('the last state is not the one of the lemma')
            rec.update(kind='lemma', lemma=n, isomorphisms=len(m), **s.eng.final(comp, z3, w2, C, m)); return
        if 'drop' in tree:
            new = S.without(st, tree['drop'], tree['turn']); rec.update(kind='drop', drop=tree['drop'], turn=tree['turn'])
            z4 = {z for z, _ in new[2]}; w4 = {w for w, _ in new[3]}; s.check(new, s.eng.drop(comp, z3, w2, z4, w4), tree['then'], path + ('then',)); return
        p = tuple(tree['pencil']); ev = S.possible_events(st, p, s.dead, [(kind, tuple(c), None if m is None else tuple(m)) for kind, c, m, _ in tree['next']] if ALL else ()); rec.update(kind='pencil', pencil=p, events=[(x[0], x[1]) for x in ev])
        if ALL and len(ev) != len(tree['next']): rec['skipped'] = [e[:2] for e in tree['next'] if (e[0], tuple(e[1]), None if e[2] is None else tuple(e[2])) not in ev]
        rec.update(s.eng.single(comp, z3, w2, p)); have = {(kind, tuple(c), None if m is None else tuple(m)): (i, t) for i, (kind, c, m, t) in enumerate(tree['next'])}
        for x, new in ev.items():
            if x not in have: raise S.Refuse(f'{x} is possible and not treated')
            i, t = have[x]; z4 = {z for z, _ in new[2]}; w4 = {w for w, _ in new[3]}
            if x[0] == 'minor': s.check(new, comp, t, path + (i,)); continue
            c2, info = s.eng.event(comp, z3, w2, p, (x[0], x[1]), z4, w4, new, t); rec.setdefault('components', []).append(((x[0], x[1]), info)); s.check(new, c2, t, path + (i,))


class Mod:
    """samples modulo a prime.  comp = a list of regular points; the component M of the state goes through one of them"""
    def __init__(s, p, seed): s.K = GF(p); s.rnd = random.Random(f'{p}:{seed}')

    def root(s): return [alg.main_sample(s.K, set(), set(), s.rnd) for _ in range(2)]

    def regular(s, comp, Z, W):
        for P in comp:
            if not alg.on_C(P, Z, W) or not alg.smooth(P, Z, W): raise alg.Refuse('a sample is not regular')

    def single(s, comp, Z, W, p):
        if not alg.keeps(Z, W, p): raise alg.Refuse('the pencil does not keep the state')
        s.regular(comp, Z, W); out = {}
        for P in comp:
            w = Path(P, Z, W, p); T = w.single(); out = {'polynomials': len(T), 'flat': w.flat, 'tied': alg.tied(P, Z, W)}
            t = s.K.rand(s.rnd); q = w.at(t)                                                      # the pencil keeps the equations
            if not alg.on_C(q, Z, W): raise alg.Refuse('the pencil does not keep the equations')
        if out['tied']:                                                                           # M is the main component: one more, unrelated sample of it
            Path(alg.main_sample(s.K, Z, W, s.rnd), Z, W, p).single()
        return out

    def event(s, comp, Z, W, p, x, Z2, W2, new, tree):
        out = []; info = []
        for P in comp:
            L, n, k, irr = alg.after(P, Z, W, p, x, s.rnd); out += L; info.append((n, k, irr))
        s.regular(out, Z2, W2)
        tied = {alg.tied(P, Z2, W2) for P in out}
        return out, {'degree': info[0][0], 'irreducible': all(i[2] for i in info), 'looked': [i[1] for i in info], 'tied': sorted(tied)}

    def drop(s, comp, Z, W, Z2, W2):
        s.regular(comp, Z, W)
        if not all(alg.tied(P, Z, W) for P in comp): raise alg.Refuse('drop: dependent conditions')
        out = [alg.main_sample(s.K, Z2, W2, s.rnd)]; s.regular(out, Z2, W2)
        if not alg.tied(out[0], Z2, W2): raise alg.Refuse('drop: the new sample')
        return out

    def final(s, comp, Z, W, C, m):
        n = 0
        for Pm, O, _ in m[:1]:
            L = list(comp)
            if all(alg.tied(P, Z, W) for P in comp): L.append(alg.main_sample(s.K, Z, W, s.rnd))
            for P in L:
                Q = alg.Pos(s.K, [[O[c] * v for v in P.H[c]] for c in (Pm.index(e) for e in range(6))], P.B); C.test(Q); n += 1
                zero = [a for a, v in chart.facts_nonzero(Q, C.Z, C.W, C.base) if v == 0]
                if set(zero) != structural(C.Z, C.W): raise alg.Refuse(f'final state: {set(zero) ^ structural(C.Z, C.W)}')
        return {'samples': n}


def structural(Z, W):
    """the quantities of chart.facts_nonzero that vanish on all of C(Z, W)"""
    return {('Q', z, z) for z in Z} | {('Q', t, w) for w in W for t in alg.TRI if set(w) <= set(t)} | {('disc',) + tuple(w) for w in W}


class Rat:
    """rational samples.  comp = 'main': M is the closure of the vector bundle M0(Z, W);  comp = (chart, position): M is the component of
    this rational position (made by the chart of the final state), for the two patterns with six conditions on one circle.
    After an event x of a position on M: f_x is irreducible over the functions on M (degree 1, or a rational sample with a discriminant that is not a
    square), and a rational point r of the new component M' with r on M (regular, |Z| + 2|W| independent conditions), f_x(r, 0) = 0, f_x(r, .) not
    identically 0 shows that M' is the closure of the set of these positions."""
    def __init__(s, seed): s.K = QField(6); s.rnd = random.Random(f'q{seed}')

    def root(s): return 'main'

    def sample(s, comp, Z, W): return alg.main_sample(s.K, Z, W, s.rnd) if comp == 'main' else alg.vary(comp[1], Z, W, s.rnd)

    def single(s, comp, Z, W, p):
        err = None
        for k in range(30):                                                                        # small numbers: a coincidence can happen by accident
            P = s.sample(comp, Z, W)
            if P is None: raise alg.Refuse('no rational sample of the main component')
            try:
                if not (alg.on_C(P, Z, W) and alg.smooth(P, Z, W)): continue
                w = Path(P, Z, W, p); T = w.single(); return {'polynomials': len(T), 'flat': w.flat, 'tries': k + 1}
            except alg.Refuse as e: err = e
        raise err

    def event(s, comp, Z, W, p, x, Z2, W2, new, tree):
        if comp != 'main': raise alg.Refuse('an event after a pattern with six conditions on a circle')
        k = 0
        for k in range(60):
            P = s.sample(comp, Z, W); f, n, w = alg.event_poly(P, Z, W, p, x)
            if f.degree() == n and (n == 1 or not s.K.is_square(f[1] * f[1] - 4 * f[0] * f[2])): break
        else: raise alg.Refuse('f_x may factor')
        r = alg.main_sample(s.K, Z2, W2, s.rnd) if len(Z2) + 2 * len(W2) < 10 and six(Z2, W2) < 6 else None; c2 = 'main'
        if r is None:                                                                              # the component of the final state that follows
            if 'lemma' not in tree: raise alg.Refuse('a pattern with six conditions on a circle that is not a last state')
            C, R = lemma(tree['lemma']); Pm, O, _ = S.match_state(new, R)[0]
            q = C.rational(s.rnd, s.K); r = alg.Pos(s.K, [[O[c] * v for v in q.H[Pm[c]]] for c in range(6)], q.B); c2 = ('chart', r)
        for _ in range(30):
            if alg.on_C(r, Z2, W2) and alg.smooth(r, Z2, W2) and alg.on_C(r, Z, W) and alg.smooth(r, Z, W) and alg.tied(r, Z, W):
                g = alg.event_poly(r, Z, W, p, x)[0]
                if g != 0 and g[0] == 0: return c2, {'degree': n, 'irreducible': True, 'looked': k + 1, 'tied': alg.tied(r, Z2, W2)}
            r = s.sample(c2, Z2, W2)
        raise alg.Refuse('the new component is not found')

    def drop(s, comp, Z, W, Z2, W2):
        if comp != 'main': raise alg.Refuse('drop: dependent conditions')
        return 'main'

    def final(s, comp, Z, W, C, m):
        Pm, O, _ = m[0]; err = None
        for k in range(30):
            P = s.sample(comp, Z, W); Q = alg.Pos(s.K, [[O[c] * v for v in P.H[c]] for c in (Pm.index(e) for e in range(6))], P.B)
            try: C.test(Q)
            except alg.Refuse as e: err = e; continue
            zero = {a for a, v in chart.facts_nonzero(Q, C.Z, C.W, C.base) if v == 0}
            if zero == structural(C.Z, C.W): return {'samples': k + 1}
            err = alg.Refuse(f'final state: {zero ^ structural(C.Z, C.W)}')
        raise err


def six(Z, W): return max(sum(c in z for z in Z) + 2 * sum(c in w for w in W) for c in range(6))


def nodes(i, engine, only=None):
    """[(node number, error or None, log)] for the tree nodes of the file i"""
    return nodes_of(json.load(gzip.open(f'{CERT}/{i}.json.gz', 'rt')), engine, only)


def nodes_of(D, engine, only=None):
    dead, gone, out = set(), set(), []
    for n, x in enumerate(D['nodes']):
        B, k = x['map'], x['key']
        if x['why'] == 'map': gone.add(B); continue
        if x['why'] == 'degen' and (only is None or n in only):
            log = []; N = Node(engine, dead, gone, [B] + x.get('to', []), log)
            try: N.check((LA(B), k, EMPTY, EMPTY), engine.root(), x['tree']); err = None
            except Bad as e: err = str(e)
            out.append((n, err, log))
        dead.add((B, k))
    return out


def tree_ids():
    out = []
    for f in sorted(glob.glob(CERT + '/*.json.gz')):
        if any(x['why'] == 'degen' for x in json.load(gzip.open(f, 'rt'))['nodes']): out.append(int(os.path.basename(f)[:-8]))
    return sorted(out)


def engine_of(argv):
    return (Mod(int(argv[2]), argv[3]), argv[4:]) if argv[1] == 'p' else (Rat(argv[2]), argv[3:])


if __name__ == '__main__':
    eng, rest = engine_of(sys.argv); outfile = rest[0]; ids = [int(v) for v in rest[1:]] or tree_ids(); t = time.time(); bad = good = 0
    with open(outfile, 'w') as F:
        for i in ids:
            for n, err, log in nodes(i, eng):
                good += err is None; bad += err is not None
                F.write(json.dumps({'file': i, 'node': n, 'error': err, 'engine': eng.K.name, 'log': log}, default=lambda o: sorted(o) if isinstance(o, (set, frozenset)) else str(o)) + '\n')
                print(i, n, 'confirmed' if err is None else f'NOT confirmed: {err}', f'{len(log)} states {time.time() - t:.0f}s', flush=True)
    print(f'{good} nodes confirmed, {bad} not, {eng.K.name}, {time.time() - t:.0f}s')
