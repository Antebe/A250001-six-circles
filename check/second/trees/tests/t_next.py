"""t_next.py -- the state after an event, and the step that gives up a condition, at exact real positions.
 R6  p* has the conditions (Z', W').  Take one of them, x, and a pencil that keeps the others and moves x.  Run the opposite pencil for a rational
     time tau, shorter than the time of its first event: p.  Then p realizes the state without x, the motion of p comes back to p* at the
     time tau, and x is its first event.  Compared: the first event of p (time, name), and the next state that states.possible_events
     computes from p, with the state read off p* directly (both with certified geometry).
 R7  p* + r R with R(X_z, X_z) = 0, R(T_w, Y) = 0 on L_w for all conditions but one, and both signs for this one, realizes the state that
     states.without gives (turn 0 and turn 1), and lies on C(Z', W') without the condition, with |Z|+2|W| independent conditions.
usage: t_next.py OUT SEED COUNT [tree|random|flat]"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
OUT = SIX + '/check/work/tests/trees'; _os.makedirs(OUT, exist_ok=True)
import sys, json, time, random, collections
import alg, states as S, realgeo as G, t_real as T
from alg import Path, Pos, bil, dot
from realgeo import K, sgn
from flint import fmpq


def same(S1, S2, turned):
    """equal states, up to turning over the triangles with the circles in `turned`"""
    A, k, Z, W = S1
    for nm in list(Z):
        if nm[0] in turned and nm not in S2[2]: A = S.flip(A, S.find_face(A, nm)); Z = Z - {nm} | {S.turned(nm)}
    return A.tokens() == S2[0].tokens() and k == S2[1] and Z == S2[2] and W == S2[3]


def position(P, e, Z, W):
    for r in (10 ** 24, 10 ** 48, 10 ** 96):
        try: return T.Position(P, e, Z, W, fmpq(1, r))
        except (ValueError, AssertionError) as err: last = err
    raise last


def rational_below(t):
    """a rational number between t/4 and t/2"""
    x = float(t.p) / float(t.q) if isinstance(t, fmpq) else float(t.mid()); return fmpq(int(x * 0.4 * 2 ** 60), 2 ** 60)


if __name__ == '__main__':
    out = open(sys.argv[1], 'w'); rnd = random.Random(sys.argv[2]); count = int(sys.argv[3]); mode = sys.argv[4] if len(sys.argv) > 4 else 'tree'; cnt = collections.Counter(); t0 = time.time(); pats = [x for x in T.patterns() if x[0] or x[1]]
    def bad(what, **k): cnt['VIOLATION ' + what] += 1; out.write(json.dumps({'what': what, **{a: str(b) for a, b in k.items()}}) + '\n'); out.flush()
    for k in range(count):
        if mode == 'tree': Z, W, _ = pats[k % len(pats)]
        else: Z, W, _ = T.random_pattern(rnd, mode == 'flat')
        x = G.rational_position(Z, W, rnd, tries=60, spread=rnd.choice([.4, .6, .8, 1.0]))
        if x is None: cnt['no position'] += 1; continue
        P, e = x
        try: q = position(P, e, Z, W)
        except (S.Refuse, ValueError, AssertionError) as err: cnt['position not used: ' + type(err).__name__] += 1; continue
        if not all(A.connected() for _, A in q.res.values()): cnt['not connected'] += 1; continue
        cnt['positions p*'] += 1
        for c in sorted(Z) + sorted(W):
            Z1, W1 = Z - {c}, W - {c}
            # R7
            y = P.X(c) if c in Z else P.T(c); rows = [r for z in Z1 for r in [alg.quad(P.X(z))]] + [alg.quad(P.T(w), v) for w in W1 for v in P.line(w)]
            for s in (1, -1):
                N = alg.kernel(rows, 10, K); R = None
                for _ in range(20):
                    co = [fmpq(rnd.randint(-9, 9)) for _ in N]; v = [dot(co, [n[i] for n in N]) for i in range(10)]; M = alg.matrix(v); g = bil(M, y, y)
                    if g != 0: R = [[u * (1 if (g > 0) == (s > 0) else -1) for u in r] for r in M]; break
                if R is None: cnt['drop: no direction'] += 1; continue
                m = max(abs(float(u.p) / float(u.q)) for r in R for u in r); ok = None
                for r in (10 ** 14, 10 ** 24, 10 ** 40):
                    P2 = Pos(K, P.H, [[a + b * fmpq(1, int(m) + 1) / r for a, b in zip(u, v)] for u, v in zip(P.B, R)])
                    try: q2 = position(P2, e, Z1, W1)
                    except (S.Refuse, ValueError, AssertionError) as err: ok = str(err); continue
                    turn = {1: 0, -1: 1}[s] if c in Z else {-1: 0, 1: 1}[s]
                    try: want = S.without(q.state(), c, turn)
                    except S.Refuse as err: ok = 'refused: ' + str(err); break
                    ok = same(want, q2.state(), ()) and alg.on_C(P2, Z1, W1) and alg.tied(P2, Z1, W1)
                    if ok is True: break
                if ok is True: cnt['drop ' + ('triangle' if c in Z else 'digon') + f' turn {turn}'] += 1
                elif isinstance(ok, str): cnt['drop not compared: ' + ok[:40]] += 1
                else: bad('drop', Z=Z, W=W, c=c, s=s, H=P.H, B=P.B, e=e)
            # R6
            for p in rnd.sample(T.PENCILS, 102 if mode == 'tree' else 30):
                if not alg.keeps(Z1, W1, p) or alg.keeps(Z, W, p): continue
                w = Path(P, Z1, W1, p); f = w.flip(c) if c in Z else w.pair(*c)
                if f.degree() < 1 or f[1] == 0: continue                                               # x does not move, or not transversally
                opp = (p[0], p[1], p[2] ^ 1); back = Path(P, Z1, W1, opp)
                try: tb = back.table()
                except alg.Refuse: continue
                kind = ('flip' if c in Z else 'pair', c)
                if kind not in tb: cnt['x is not an ordinary event for this pencil'] += 1; continue
                g = tb.pop(kind); d = g[0] // K.poly([0, 1]); tb['rest'] = d, 1                           # the zero 0 of f_x taken out
                try: first = G.precise(lambda: G.first_event(tb, skip=()))
                except ValueError: cnt['two events together'] += 1; continue
                tau = rational_below(first[0]) if first else fmpq(1)
                if tau == 0: continue
                P1 = back.at(tau); P1 = Pos(K, P1.H, P1.B); e1 = e
                if p[2] < 2: e1 = G.precise(lambda: T.future_at(back, e, tau))
                fw = Path(P1, Z1, W1, p)
                try: t1 = fw.single()
                except alg.Refuse: cnt['p is not generic'] += 1; continue
                f1 = G.precise(lambda: G.first_event(t1, skip=()))
                if f1 is None or f1[0] != tau or f1[1] != kind: bad('first event', p=p, Z=Z, W=W, c=c, tau=tau, first=f1); continue
                try: q1 = position(P1, e1, Z1, W1)
                except (S.Refuse, ValueError, AssertionError) as err: cnt['p not used: ' + type(err).__name__] += 1; continue
                name = G.precise(lambda: T.event_name(fw, e1, kind, tau))
                try: ev = S.possible_events(q1.state(), p, lambda C, k: False)
                except S.Refuse as err:
                    cnt['pencil refused: ' + str(err).split(':')[0][:60]] += 1; continue
                if name not in ev: bad('event not possible', p=p, Z=Z, W=W, c=c, name=name, ev=list(ev), H=P1.H, B=P1.B, e=e1); continue
                if not same(ev[name], q.state(), (c,)): bad('next state', p=p, Z=Z, W=W, c=c, name=name, H=P1.H, B=P1.B, e=e1); continue
                cnt[f'next state {name[0]} D{p[2]}'] += 1; cnt[f'next state size ({len(Z)},{len(W)})'] += 1
        if k % 50 == 0: print(k, f'{time.time() - t0:.0f}s', dict(cnt), flush=True)
    print('END', f'{time.time() - t0:.0f}s'); print(json.dumps(dict(sorted(cnt.items())), indent=1))
