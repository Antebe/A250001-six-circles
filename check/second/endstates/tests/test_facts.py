"""test_facts.py -- the facts of facts.py at real degenerate positions.   Random planes, random points of contact on their lines, and a random sphere through the triple points
that touches these lines (a random element of the linear space of such forms, kept if it has the signature (3,1) and meets all six planes).  The state (A, key, Z, W) that the
position realizes is read from a drawing next to it (geom.state_of);  then every fact is evaluated at the position itself.
usage: test_facts.py SEED COUNT [name of a state: its Z, W;  else random ones of all states]"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, json, random, time, itertools, os
import mpmath as mp
import geom, facts
from arr import *
HERE = os.path.dirname(os.path.abspath(__file__))


def nullspace(R, n):
    """a basis of {q: R q = 0} (mp matrices, gaussian elimination with full pivoting)"""
    R = [list(r) for r in R]; piv = []; rows = list(range(len(R))); cols = list(range(n))
    for k in range(len(R)):
        i, j = max(((i, j) for i in range(k, len(R)) for j in cols), key=lambda t: abs(R[t[0]][t[1]]))
        if abs(R[i][j]) < mp.mpf(10) ** -30: raise Bad('dependent')
        R[k], R[i] = R[i], R[k]; p = R[k][j]; R[k] = [x / p for x in R[k]]
        for l in range(len(R)):
            if l != k and R[l][j] != 0: f = R[l][j]; R[l] = [x - f * y for x, y in zip(R[l], R[k])]
        piv.append(j); cols.remove(j)
    out = []
    for f in cols:
        v = [mp.mpf(0)] * n; v[f] = mp.mpf(1)
        for k, j in enumerate(piv): v[j] = -R[k][f]
        out.append(v)
    return out


MON = list(itertools.combinations_with_replacement(range(4), 2))
def rowof(x, y): return [x[i] * y[i] if i == j else x[i] * y[j] + x[j] * y[i] for i, j in MON]


def random_position(Z, W, rnd, tries=4000):
    for _ in range(tries):
        H = [[mp.mpf(rnd.gauss(0, 1)) for _ in range(4)] for _ in range(6)]; R = []
        for z in Z: v = geom.X(*[H[c] for c in z]); R.append(rowof(v, v))
        for w in W:
            L = [geom.X(H[w[0]], H[w[1]], u) for u in geom.UNIT]; a, b = L[0], L[1]; t = rnd.gauss(0, 1); T = geom.comb((1, a), (t, b)); R += [rowof(T, T), rowof(T, a)]
        if len(R) > 9: raise Bad('too many conditions')
        N = nullspace(R, 10) if R else [[mp.mpf(int(i == j)) for j in range(10)] for i in range(10)]; co = [rnd.gauss(0, 1) for _ in N]; q = [sum(c * v[i] for c, v in zip(co, N)) for i in range(10)]
        Q = [[None] * 4 for _ in range(4)]
        for (i, j), v in zip(MON, q): Q[i][j] = Q[j][i] = v
        E, U = mp.eigsy(mp.matrix(Q)); neg = sum(x < 0 for x in E)
        if min(abs(x) for x in E) < mp.mpf(10) ** -10: raise Bad('only degenerate forms')           # three contacts on one circle: the linear conditions have no other solution
        if neg == 3: Q = [[-x for x in r] for r in Q]; E = [-x for x in E]
        elif neg != 1: continue
        i = min(range(4), key=lambda i: E[i]); e = [U[j, i] for j in range(4)]
        P = geom.Pos(Q, H, e)
        if all(geom.bil(P.D, h, h) > 0 for h in H): return P
    return None


def check(P, S, pts, o, basis=None):
    """the facts that fail at the position"""
    o1 = geom.o1_of(P, S); pts = dict(pts); named = list(pts)
    for z in S.z:
        for x, y in itertools.combinations(z, 2):
            if sum({x, y} <= set(q) for q in S.z) == 1: p = S.second(x, y); pts[p] = geom.second_point(P, S, x, y); named.append(p)
    F = facts.facts(S, named, named[:4] if basis is None else basis); bad = []; small = mp.inf
    for name, ex, circles, glob, sign in F:
        v = geom.value(P, pts, ex); s = 1
        for g in glob: s *= {'o': o, "o'": o1}[g]
        small = min(small, abs(v))
        if not v * s * sign > 0: bad.append((name, mp.nstr(v, 5), sign))
    return len(F), bad, small, o1


if __name__ == '__main__':
    seed, count = int(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(seed); ST = json.load(open(SIX + '/check/second/endstates/data/states.json')); names = [sys.argv[3]] if len(sys.argv) > 3 else list(ST)
    names = [n for n in names if len(ST[n]['Z']) + 2 * len(ST[n]['W']) <= 9]; t = time.time(); n = tot = fails = und = nopos = alone = 0; seen = set(); per = {}
    for i in range(count):
        nm = names[i % len(names)]; perm = list(range(6)); rnd.shuffle(perm); f = lambda t: tuple(sorted(perm[c] for c in t)); Z, W = [f(z) for z, _ in ST[nm]['Z']], [f(w) for w, _ in ST[nm]['W']]
        try: P = random_position(Z, W, rnd)
        except Bad: P = None
        if P is None: nopos += 1; continue
        try: S, pts, o, _ = geom.state_of(P, Z, W, turn={z: rnd.choice((1, -1)) for z in Z})
        except Bad as e: und += 1; continue
        if any(not S.A.cyc[c] for c in C6): alone += 1; continue                                    # a circle that crosses no other one: the faces of the map do not describe the position
        k, bad, small, o1 = check(P, S, pts, o); n += 1; tot += k; per[nm] = per.get(nm, 0) + 1; seen.add((tuple(sorted((len(S.A.cyc[c]) for c in C6))), S.key))
        if bad: fails += 1; print('FAIL', nm, Z, W, S.key, o, o1, bad[:6], flush=True)
        if (i + 1) % 200 == 0: print(i + 1, 'positions', n, 'facts', tot, 'positions with a wrong fact', fails, 'undecided', und, 'none', nopos, f'{time.time() - t:.0f}s', flush=True)
    print('END', count, 'positions', n, 'facts', tot, 'positions with a wrong fact', fails, 'undecided', und, 'no position', nopos, 'with a circle without crossings', alone, 'different (crossings, key)', len(seen), f'{time.time() - t:.0f}s'); print(per)
