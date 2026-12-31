"""t_real.py -- real degenerate positions against the claims of Section 14.3 (everything exact or certified).
For exact rational positions p with triple points Z and contacts W (realgeo.rational_position; patterns of the trees and others) and for
every pencil that keeps them:
 R1  all 2^(|Z|+|W|) resolutions p + r R are drawings;  their arrangements are the ones that the state logic derives from the first one
 R2  the table of events (alg.Path) has the predicted degrees;  'plane' (a circle shrinks to a point) is never the first event
 R3  the first event of p is an ordinary one: every resolution has the same first event, with the same circles and sides, and the
     name is in the list of every resolution;  if the state logic accepts the pencil, the event is among its possible events
 R4  the first event of p is an exceptional one (contact at X_z, fourth circle at X_z, b through T_w): the state logic refuses the pencil, and
     the event that TREES.tex names for this case (collapse, minor, flip of w + b) is in the list of a resolution
 R5  no event: the end is among the ends that the state logic allows (cone, flat circle, wedge, strip, disc)
usage: t_real.py OUT SEED COUNT [tree|random|flat]"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
OUT = SIX + '/check/work/tests/trees'; _os.makedirs(OUT, exist_ok=True)
import sys, os, json, time, random, itertools, collections, gzip, glob
import alg, states as S, realgeo as G
from alg import Path, Pos, bil, dot, PAIRS, TRI, X3
from realgeo import sgn, ball, a_, K
from flint import fmpq, arb, ctx

PENCILS = [(a, b, d) for d in (0, 1) for a in range(6) for b in range(a, 6)] + [(a, b, d) for d in (2, 3) for a in range(6) for b in range(6) if a != b]


def small_face(H, B, e, z, eta, X=None):
    """the inner sides {c: 1 if in the disc} of the small face near the special point: triangle z (eta = sign of Q at X_z), or digon / gap
    of the pair z (eta = sign of Q at the point of contact X)"""
    out = {}
    if len(z) == 3:
        X = X3(*(H[c] for c in z)); o = -sgn(bil_e(B, e, X)); X = [o * v for v in X]
        for c in z:
            u, v = (H[d] for d in z if d != c)
            for g in ([0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [1, 2, 3, 5]):
                l = X3(u, v, [fmpq(k) for k in g])
                try: q = sgn(bil(B, X, l))
                except G.Unsure: continue
                if q: break                                                              # (0 is possible in the special coordinates of a chart)
            else: raise G.Unsure
            out[c] = 1 if -eta * sgn(dot(H[c], l)) * q < 0 else 0
        return out
    c, d = z; o = -sgn(bil_e(B, e, X)); X = [o * v for v in X]
    for p, q in ((c, d), (d, c)):                                                       # the small arc of p near X, its side for q
        for g in ([0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]):
            for g2 in ([0, 1, 1, 2], [1, 0, 3, 1]):
                n = X3(H[p], [fmpq(k) for k in g], [fmpq(k) for k in g2])
                try: s = sgn(bil(B, X, n))
                except G.Unsure: continue
                if s: break
            else: continue
            break
        else: raise G.Unsure
        out[q] = 1 if -eta * sgn(dot(H[q], n)) * s < 0 else 0
    return out


def bil_e(B, e, X): return dot([dot(r, e) for r in B], X)


def lift(M, t):
    """matrix of polynomials at the time t (exact or ball)"""
    if isinstance(t, fmpq): return [[f(t) for f in r] for r in M]
    ev = lambda f: sum((a_(f[i]) * t ** i for i in range(f.degree(), -1, -1)), arb(0)) if f != 0 else arb(0)
    return [[ev(f) for f in r] for r in M]


def contact(H, B, w):
    """the double zero on L_w, of a position in balls or exact"""
    c, d = w; g = [[fmpq(k) for k in v] for v in ([3, 1, 4, 1], [5, 9, 2, 6], [5, 3, 5, 8])]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        u, v = X3(H[c], H[d], g[i]), X3(H[c], H[d], g[j]); uu, uv, vv = bil(B, u, u), bil(B, u, v), bil(B, v, v)
        try:
            if sgn(vv) != 0: return [vv * p - uv * q for p, q in zip(u, v)]
        except G.Unsure: pass
        try:
            if sgn(uu) != 0: return [uv * p - uu * q for p, q in zip(u, v)]
        except G.Unsure: pass
    raise G.Unsure


def event_name(w, e, x, t):
    """(kind, circles, sides) of the ordinary event x = ('flip', R), ('pair', cd), ('minor', S) of the path w at the time t"""
    kind, c = x
    if kind == 'minor': return 'minor', c, None
    f = w.flip(c) if kind == 'flip' else w.pair(*c)                                       # not divided by structural factors: its sign is the one of Q at the point
    H, B = lift(w.H, t), lift(w.B, t); d = f.derivative(); eta = -sgn(d(t) if isinstance(t, fmpq) else lift([[d]], t)[0][0])      # the sign of f before t
    e2 = future_at(w, e, t)
    if kind == 'flip': X = X3(*(H[q] for q in c)); inner = small_face(H, B, e2, c, eta)
    else: X = contact(H, B, c); inner = small_face(H, B, e2, c, eta, X)                    # f = B(u,u)B(v,v) - B(u,v)^2 > 0: no crossing, Q > 0 at the contact
    o = -sgn(bil_e(B, e2, X)); m = [None] * 6
    for q in range(6): m[q] = inner[q] if q in inner else (1 if sgn(dot(H[q], X)) * o < 0 else 0)
    return {'flip': 'flip', 'pair': 'collapse' if kind == 'pair' and eta < 0 else 'create'}[kind], c, tuple(m)


def future_at(w, e, t):
    """a future vector for the position at the time t: for a change of the sphere, two points of the circle a do not move"""
    if w.p[2] >= 2: return e
    if not hasattr(w, '_f'):
        P = w.P; h = P.H[w.p[0]]; nu = [r / alg.det4(P.B) for r in [dot(x, h) for x in alg.adj(P.B)]]; k = dot(h, e) / dot(h, nu); w._f = [x - k * y for x, y in zip(e, nu)]
    return w._f                                                                          # the projection of e to the plane a: inside the circle a, which does not move


class Position:
    """an exact position p with its base arrangement A (all X_z outside, all digons present), names and resolutions"""
    def __init__(s, P, e, Z, W, r):
        s.P, s.e, s.Zc, s.Wc = P, e, sorted(Z), sorted(W); s.key = G.key(P); n = len(Z) + len(W); s.res = {}
        for eps in itertools.product((1, -1), repeat=n):
            R = G.resolution(P, Z, W, eps, r)
            if n and not (alg.det4(R.B) < 0 and bil(R.B, e, e) < 0): raise ValueError('resolution too large')
            s.res[eps] = R, G.precise(G.arrangement, R, e)
        base = tuple([1] * len(Z) + [-1] * len(W)); s.base = base; s.A = s.res[base][1]; Zn, Wn = [], []
        for z in s.Zc: m = {**G.outer(P, e, P.X(z), z), **small_face(P.H, P.B, e, z, 1)}; Zn.append((z, tuple(m[c] for c in range(6))))
        for w in s.Wc: m = {**G.outer(P, e, P.T(w), w), **small_face(P.H, P.B, e, w, -1, P.T(w))}; Wn.append((w, tuple(m[c] for c in range(6))))
        s.Z, s.W = frozenset(Zn), frozenset(Wn); s.names = Zn + Wn; s.T = S.special(s.A, s.Z, s.W)
        if s.T is None: raise AssertionError('a real position with faces that have a common vertex')
        comb = dict(S.resolutions(s.A, s.T))                                                     # R1
        for eps, (R, B) in s.res.items():
            sub = frozenset(nm for nm, x, y in zip(s.names, eps, base) if x != y)
            if comb[sub].tokens() != B.tokens(): raise AssertionError(f'resolution {eps}')
        s.lists = {}

    def state(s): return s.A, s.key, s.Z, s.W


def study(q, p, cnt, out, meta):
    P, e = q.P, q.e; Z, W = set(q.Zc), set(q.Wc); a, b, D = p; w = Path(P, Z, W, p)
    try: T = w.single()
    except alg.Refuse as err: cnt['not generic'] += 1; return None
    def run():
        first = G.first_event(T, skip=()); return first
    first = G.precise(run)
    if first and first[1][0] == 'plane': cnt['VIOLATION plane first'] += 1; out.write(json.dumps({**meta, 'p': p, 'what': 'plane first', 'x': str(first)}) + '\n'); return None
    X = S.proper(q.A, q.W)
    try: ev, why = S.possible_events(q.state(), p, lambda C, k: False), None
    except S.Refuse as err: ev, why = None, str(err)
    lonely = any(not any((c, d) in X for d in range(6)) for c in range(6))
    ends = S.possible_ends(q.A, q.T, q.Z, q.W, p) if not lonely else None
    def bad(what, **k): cnt['VIOLATION ' + what] += 1; out.write(json.dumps({**meta, 'p': p, 'what': what, 'H': str(P.H), 'B': str(P.B), 'e': str(e), 'Z': str(q.Zc), 'W': str(q.Wc), **{x: str(y) for x, y in k.items()}}) + '\n')
    x = first[1] if first else None
    if x is None or x == 'sphere' or x[0] == 'flat':                                      # R5
        kind = {None: 'none', 'sphere': 'cone'}.get(x if not isinstance(x, tuple) else 0, x)
        if x is None: kind = ('disc' if a == b else 'wedge') if D < 2 else 'strip'
        if lonely: cnt['end, a circle that crosses nothing'] += 1; return None
        if kind not in ends: bad('end', kind=kind, ends=ends)
        cnt[f'end {kind if isinstance(kind, str) else "flat"}'] += 1; cnt['ends with W' if W else 'ends without W'] += 1; return None
    t = first[0]; z3, w2 = Z, W
    exc = x[0] in ('touch', 'meet') or x[0] == 'minor' and any(set(z) <= set(x[1]) for z in z3)
    if exc:                                                                                # R4
        if why is None: bad('exceptional event not refused', x=x)
        L = [{(n[0], n[1]) for n, _, _ in S.kf.events(A, q.key, p)[1]} for _, A in q.res.values()]      # Lemma 'first event' (b): the excluded event is in a list
        want = ('collapse', x[1]) if x[0] == 'touch' else ('flip', tuple(sorted(x[1] + (b,)))) if x[0] == 'meet' else x
        if not (all(want in l for l in L) if x[0] == 'minor' else any(want in l for l in L)): bad('excluded event in no list', x=x)
        cnt['excluded event found in the lists'] += 1
        cnt[f'exceptional {x[0]}'] += 1; cnt['refused: ' + why.split(':')[0]] += 1 if why else 0; return None
    name = G.precise(lambda: event_name(w, e, x, again(T, x, t)))
    for eps, (R, A) in q.res.items():                                                     # R3
        if eps not in q.lists: q.lists[eps] = {}
        w2_ = Path(R, set(), set(), p); T2 = w2_.table(); g = G.precise(lambda: G.first_event(T2))
        if g is None or g[1] == 'sphere' or g[1][0] not in ('flip', 'pair', 'minor'): return ('retry', 'resolution', eps, str(g), name)
        nm = G.precise(lambda: event_name(w2_, e, g[1], again(T2, g[1], g[0])))
        if nm != name: return ('retry', 'other first event', eps, nm, name)
        if name not in {tuple(n) for n, _, _ in S.kf.events(A, q.key, p)[1]}: bad('not in the list of a resolution', eps=eps, name=name)
    cnt[f'event {name[0]} D{D}'] += 1; cnt[f'state ({len(Z)},{len(W)})'] += 1; cnt['resolutions'] += len(q.res)
    if ev is not None:
        cnt['accepted pencils'] += 1
        if name not in ev: bad('possible event missing', name=name, ev=list(ev))
    return x, t, w, name, ev


def again(T, x, t):
    """the time t of the event x, with the present precision"""
    if isinstance(t, fmpq): return t
    for s, _ in G.positive_roots(T[x][0]):
        if s.overlaps(t): return s
    raise G.Unsure


def patterns():
    """[(Z, W, pencils)] of the trees"""
    out = {}
    def walk(t, Z, W):
        k = (tuple(sorted(Z)), tuple(sorted(W))); out.setdefault(k, set())
        if 'lemma' in t: return
        if 'drop' in t: c = tuple(t['drop']); walk(t['then'], Z - {c}, W - {c}); return
        out[k].add(tuple(t['pencil']))
        for kind, c, m, sub in t['next']: walk(sub, *(alg.moved_state(Z, W, ('flip' if kind == 'flip' else 'minor' if kind == 'minor' else 'pair', tuple(c)))))
    for f in glob.glob(SIX + '/proofs/keyflow/*.json.gz'):
        for x in json.load(gzip.open(f, 'rt'))['nodes']:
            if x['why'] == 'degen': walk(x['tree'], set(), set())
    return sorted((set(Z), set(W), sorted(p)) for (Z, W), p in out.items())


def random_pattern(rnd, flat=False):
    while True:
        Z, W = set(), set(); n = rnd.randint(1, 5)
        if flat: a, b, c = rnd.sample(range(6), 3); W = {tuple(sorted((a, c))), tuple(sorted((b, c)))}
        for _ in range(n if not flat else rnd.randint(0, 3)):
            if rnd.random() < .5: Z.add(tuple(sorted(rnd.sample(range(6), 3))))
            else: W.add(tuple(sorted(rnd.sample(range(6), 2))))
        if any(set(w) <= set(z) for w in W for z in Z) or len(Z) + 2 * len(W) > 8 or max(sum(c in z for z in Z) + 2 * sum(c in w for w in W) for c in range(6)) > 5: continue
        ps = [p for p in PENCILS if alg.keeps(Z, W, p)]
        if flat: ps = [p for p in ps if p[2] < 2 and {p[0], p[1]} == {a, b}]
        if ps and Z | W: return Z, W, ps


if __name__ == '__main__':
    out = open(sys.argv[1], 'w'); seed = sys.argv[2]; count = int(sys.argv[3]); mode = sys.argv[4] if len(sys.argv) > 4 else 'tree'; rnd = random.Random(seed); cnt = collections.Counter(); t0 = time.time(); pats = patterns()
    for k in range(count):
        if mode == 'tree': Z, W, ps = pats[k % len(pats)]; ps = ps + [p for p in PENCILS if alg.keeps(Z, W, p) and p not in ps and rnd.random() < .3]
        else: Z, W, ps = random_pattern(rnd, mode == 'flat')
        x = G.rational_position(Z, W, rnd, tries=60, spread=rnd.choice([.4, .6, .8, 1.0]))
        if x is None: cnt['no position'] += 1; continue
        P, e = x; q = None
        for r in (10 ** 24, 10 ** 48, 10 ** 96):
            try: q = Position(P, e, Z, W, fmpq(1, r)); break
            except (ValueError, AssertionError, S.Refuse) as err: last = f'{type(err).__name__}: {err}'
        if q is None:
            cnt['position not used: ' + last[:60]] += 1; out.write(json.dumps({'k': k, 'Z': sorted(Z), 'W': sorted(W), 'what': last}) + '\n'); continue
        if not all(A.connected() for _, A in q.res.values()):                                  # the checkers refuse such a state
            cnt['a resolution is not connected: state not used'] += 1; continue
        cnt['positions'] += 1; qs = {0: q}
        for p in ps:
            for i, r in enumerate((10 ** 24, 10 ** 48, 10 ** 96)):
                if i not in qs: qs[i] = Position(P, e, Z, W, fmpq(1, r))
                res = study(qs[i], p, cnt, out, {'k': k})
                if not (isinstance(res, tuple) and res[0] == 'retry'): break
            else: cnt['VIOLATION ' + res[1]] += 1; out.write(json.dumps({'k': k, 'p': p, 'Z': sorted(Z), 'W': sorted(W), 'what': str(res), 'H': str(P.H), 'B': str(P.B), 'e': str(e)}) + '\n')
            cnt['tests'] += 1
        if k % 50 == 0: print(k, f'{time.time() - t0:.0f}s', dict(cnt), flush=True)
        out.flush()
    print('END', f'{time.time() - t0:.0f}s'); print(json.dumps(dict(sorted(cnt.items())), indent=1))
