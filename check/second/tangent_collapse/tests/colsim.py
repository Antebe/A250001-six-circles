"""colsim: the motion of section 13 carried out numerically on true drawings (written for this review).
For a drawing and an admissible (c, s): step 1 (shrink c towards a random point O of side s), step 2 (the circles tangent to c at P1,
into side s), step 3 (turn c about P1, P2 in both directions); every first event is computed exactly from the pencil and recorded.
Checks: the first events of steps 1 and 2 are triangle collapses, T1 and T2 are triangle faces of my list with these apexes and form
a pair; the first event of each direction of step 3 is in my event list and in the repository's (colverify.events) for that
direction.  At the end positions of 'tri' and 'tan' events (and at a random position between step 2 and the event) the limit is
written in a gauge with the circles of the equations in planes 0..4; a case of the arrangement must satisfy all its terms there
(>= 0); terms that are 0 there must vanish identically on the solutions of the equations (Lemma 13.1).  cwd = check/work."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, os, random, itertools, collections, time
import mpmath
TOOLS = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, TOOLS)
sys.path[1:1] = [SIX + '/check/first']; os.chdir(SIX + '/check/work')
import drawing as DW, realframe as RF, arr, cases as CS, colevents as CE, frame as FR, colchk as CC
import colverify as CV
mpmath.mp.dps = 50
EPS = mpmath.mpf(10) ** -30
DATA = SIX + '/check/work/data/arr_6.txt'
TRI = FR.TRI


def ip(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] - a[3] * b[3]
def lin(a, x, b, y): return [a * u + b * v for u, v in zip(x, y)]
def nrm(c): return [x / mpmath.sqrt(ip(c, c)) for x in c]


def quad_roots(a2, a1, a0):
    if abs(a2) < EPS: return [-a0 / a1] if abs(a1) > EPS else []
    d = a1 * a1 - 4 * a2 * a0
    if d < 0: return []
    r = mpmath.sqrt(d); return [(-a1 + r) / (2 * a2), (-a1 - r) / (2 * a2)]


def nrm_null(q): return [x / q[3] for x in q]


def random_point(rng):
    z = (mpmath.mpf(rng.gauss(0, 1)), mpmath.mpf(rng.gauss(0, 1))); n2 = z[0] ** 2 + z[1] ** 2
    return [z[0], z[1], (n2 - 1) / 2, (n2 + 1) / 2]


class Sim:
    def __init__(s, D):
        s.D = D; s.AR = D.AR; s.col = CE.Col(D.AR); s.A = D.AR.cxs()
        s.cv = {k: [RF.mp(x) for x in D.c[k]] for k in range(6)}            # planar disc: <p, c> < 0
        s.code = {k: [D.sigma[k] * x for x in s.cv[k]] for k in range(6)}  # the disc of the code (S = 1): <p, code_k> < 0
        s.V = RF.vertex_vectors(D)                                          # code vertex -> future null vector
        for v, x in s.V.items():
            for k in range(6):
                if k in s.AR.X[v]: continue
                assert (ip(x, s.code[k]) < 0) == (s.AR.S[(v, k)] == 1)

    def first(s, cands):
        """the smallest positive parameter among (t, description)"""
        cands = [(t, d) for t, d in cands if t > EPS]
        cands.sort(key=lambda x: x[0])
        if len(cands) > 1 and cands[1][0] - cands[0][0] < mpmath.mpf(10) ** -20: return None, f'two events at once: {cands[0][1]} {cands[1][1]}'
        return cands[0] if cands else (None, 'no event')

    def run(s, c, sd, rng):
        out = {}
        cs_ = s.code[c] if sd == 1 else [-x for x in s.code[c]]            # side sd = {<p, cs_> < 0}
        while True:
            o = random_point(rng)
            if ip(o, cs_) < 0: break
        k0 = ip(cs_, o); others = [y for y in range(6) if y != c]
        fixed = {v: x for v, x in s.V.items() if c not in s.AR.X[v]}
        # step 1: c(t) = cs_ - t o
        ev = [(ip(x, cs_) / ip(x, o), ('vertex', v)) for v, x in fixed.items()]
        for y in others:
            a, b = ip(cs_, s.cv[y]), ip(o, s.cv[y])
            for r in quad_roots(b * b, -2 * (a * b - k0), a * a - 1): ev.append((r, ('tangent', y)))
        t1, e1 = s.first(ev)
        if t1 is None: return {'error': 'step 1: ' + e1}
        if e1[0] != 'vertex': return {'error': f'step 1 ends with {e1}', 'violation': True}
        w1 = e1[1]; c1 = nrm(lin(1, cs_, -t1, o)); p1 = s.V[w1]
        T1 = s.collapsed(c, sd, w1, c1)
        if T1 is None: return {'error': f'step 1: the vertex {w1} is not the apex of a collapsing triangle of my list', 'violation': True}
        # step 2: c(u) = c1 - u p1
        ev = [(ip(x, c1) / ip(x, p1), ('vertex', v)) for v, x in fixed.items() if v != w1]
        for y in others:
            b = ip(p1, s.cv[y])
            if abs(b) < EPS: continue
            for sg in (1, -1): ev.append(((ip(c1, s.cv[y]) - sg) / b, ('tangent', y)))
        u2, e2 = s.first(ev)
        if u2 is None: return {'error': 'step 2: ' + e2}
        if e2[0] != 'vertex': return {'error': f'step 2 ends with {e2}', 'violation': True}
        w2 = e2[1]; c2 = lin(1, c1, -u2, p1); p2 = s.V[w2]
        T2 = s.collapsed(c, sd, w2, c2, exclude=(T1,))
        if T2 is None: return {'error': f'step 2: the vertex {w2} is not the apex of a collapsing triangle of my list', 'violation': True}
        assert abs(ip(c2, p1)) < EPS and abs(ip(c2, p2)) < EPS
        # orthonormal basis of W = {p1, p2}^perp: e1 = c2, e2
        base = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
        M = mpmath.matrix([[p1[0], p1[1], p1[2], -p1[3]], [p2[0], p2[1], p2[2], -p2[3]], [c2[0], c2[1], c2[2], -c2[3]]])
        # e2: orthogonal to p1, p2, c2 (Lorentz): solve M x = 0
        best = None
        for drop in range(4):
            keep = [j for j in range(4) if j != drop]; Ms = mpmath.matrix([[M[i, j] for j in keep] for i in range(3)])
            if abs(mpmath.det(Ms)) > EPS:
                rhs = mpmath.matrix([-M[i, drop] for i in range(3)]); sol = mpmath.lu_solve(Ms, rhs)
                x = [None] * 4; x[drop] = mpmath.mpf(1)
                for n_, j in enumerate(keep): x[j] = sol[n_]
                best = x; break
        e2v = nrm(best); out.update({'T1': T1, 'T2': T2, 'pair': (T1['circles'], T2['circles'])})
        # which direction moves the arc A (after the base of T1 in C[c]) into side sd
        n = len(s.C(c)); i1, i2 = T1['base'], T2['base']
        A_int = [s.C(c)[(i1 + 2 + k) % n] for k in range((i2 - i1 - 2) % n)] if (i2 - i1) % n > 2 else []
        B_int = [s.C(c)[(i2 + 2 + k) % n] for k in range((i1 - i2 - 2) % n)] if (i1 - i2) % n > 2 else []
        sgnA = None
        for arcv, fl in ((A_int, 1), (B_int, -1)):
            near = lambda q, r: max(abs(a - b) for a, b in zip(nrm_null(q), nrm_null(r))) < mpmath.mpf(10) ** -15
            for v in arcv:
                x = next(z for z in s.AR.X[v] if z != c)
                pts = s.crossings(c2, s.cv[x])
                if pts is None: continue
                if x in T1['circles'] or x in T2['circles']:
                    good = [q for q in pts if not near(q, p1) and not near(q, p2)]          # the crossing that is not the collapsed point
                else: good = [q for q in pts if all((ip(q, s.code[k]) < 0) == (s.AR.S[(v, k)] == 1) for k in range(6) if k not in (c, x))]
                if len(good) == 1: sgnA = fl * (1 if ip(good[0], e2v) > 0 else -1); break
            if sgnA is not None: break
        if sgnA is None: sgnA = s.arc_by_order(c, c2, e2v, T1, T2, p1, p2)
        if sgnA is None: return dict(out, error='could not identify the arcs')
        # step 3 in both directions: c(th) = cos th c2 + sin th (dir e2), th in (0, pi)
        res = {}
        for dr in (1, -1):
            f2 = [dr * x for x in e2v]; ev = []
            for v, x in fixed.items():
                if v in (w1, w2): continue
                a_, b_ = ip(c2, x), ip(f2, x); th = mpmath.atan2(-a_, b_)
                th = th % mpmath.pi
                ev.append((th, ('vertex', v)))
            eqth = []
            for y in others:
                a_, b_ = ip(c2, s.cv[y]), ip(f2, s.cv[y]); R = mpmath.sqrt(a_ * a_ + b_ * b_); ph = mpmath.atan2(b_, a_)
                on1, on2 = abs(ip(p1, s.cv[y])) < EPS, abs(ip(p2, s.cv[y])) < EPS
                if on1 or on2:
                    # y through P1 or P2: its projection to W has length 1, so <c(th), y> = cos(th - ph) touches +-1 once in a half turn:
                    # tangency at that point, or c = +-y if y passes through both points
                    ev.append((ph % mpmath.pi, ('tangent', y)))
                    if on1 and on2: eqth.append(ph % mpmath.pi)
                    continue
                if R < 1 - EPS: continue
                for sg in (1, -1):
                    ac = mpmath.acos(min(mpmath.mpf(1), mpmath.mpf(1) / R))
                    for th in (ph + ac, ph - ac):
                        th = th % (2 * mpmath.pi)
                        if th < mpmath.pi: ev.append((th, ('tangent', y)))
                    ph = ph + mpmath.pi
            pos = sorted((t, d) for t, d in ev if t > EPS)
            if pos and any(abs(pos[0][0] - t) < mpmath.mpf(10) ** -20 for t in eqth):
                # c reaches a circle y through P1 and P2: all vertices of y are met at the same time; the event is c = y
                th = pos[0][0]; e = next(d for t, d in pos if abs(t - th) < mpmath.mpf(10) ** -20 and d[0] == 'tangent' and abs(ip(p1, s.cv[d[1]])) < EPS and abs(ip(p2, s.cv[d[1]])) < EPS)
            else: th, e = s.first(ev)
            if th is None: res[dr] = ('error', e); continue
            if e[0] == 'vertex':
                a, b = s.AR.X[e[1]]; name = ('tri', tuple(sorted((c, a, b))))
            else:
                y = e[1]; on1 = abs(ip(p1, s.cv[y])) < EPS; on2 = abs(ip(p2, s.cv[y])) < EPS
                if on1 and on2: name = ('eq', y)
                elif on1: name = ('tan', T1['circles'], y)
                elif on2: name = ('tan', T2['circles'], y)
                elif y in s.col.neighbours(c): name = ('dig', y)
                else: name = ('out', y)
            cth = lin(mpmath.cos(th), c2, mpmath.sin(th), f2)
            res[dr] = (name, th, cth, lin(mpmath.cos(th / 2), c2, mpmath.sin(th / 2), f2))
        out['dirA'] = sgnA; out['res'] = res; out['c2'] = c2; out['p1'], out['p2'] = p1, p2; out['csign'] = 1 if sd == 1 else -1
        return out

    def C(s, c): return s.AR.C[c]

    def arc_by_order(s, c, c2, e2v, T1, T2, p1, p2):
        """fallback: the cyclic order of the crossings of the circle c2 with the other circles, compared with C[c] (feet of T1, T2 merged
        into P1, P2); returns the sign of <m, e2> for points m of the arc A, or None if the order does not decide"""
        n = len(s.C(c)); i1, i2 = T1['base'], T2['base']; feet1 = {s.C(c)[i1], s.C(c)[(i1 + 1) % n]}; feet2 = {s.C(c)[i2], s.C(c)[(i2 + 1) % n]}
        code = []
        for v in s.C(c):
            lab = 'P1' if v in feet1 else 'P2' if v in feet2 else next(z for z in s.AR.X[v] if z != c)
            if not code or code[-1] != lab or lab not in ('P1', 'P2'): code.append(lab)
        if code[0] == code[-1] and code[0] in ('P1', 'P2') and len(code) > 1: code.pop()
        # the arc A in this list: the labels after P1 and before P2 (cyclically, in the order of C[c])
        k1 = code.index('P1'); k2 = code.index('P2'); A = [code[(k1 + 1 + t) % len(code)] for t in range((k2 - k1 - 1) % len(code))]
        # geometric order along c2: angle of every crossing in a frame of the plane of c2
        near = lambda q, r: max(abs(a - b) for a, b in zip(nrm_null(q), nrm_null(r))) < mpmath.mpf(10) ** -15
        pts = []
        for y in range(6):
            if y == c: continue
            q = s.crossings(c2, s.cv[y])
            if q is None: continue
            for x in q:
                if near(x, p1) or near(x, p2): continue
                pts.append((x, y))
        # a frame: u = p1 + p2 direction etc.; use the angle of the projection to span(p1, e2) relative to p2 is not needed: sort by the
        # angle theta with x ~ cos(theta) a + sin(theta) b + timelike part, a, b orthonormal in the plane of c2 orthogonal to a timelike vector
        t0 = [x + y for x, y in zip(nrm_null(p1), nrm_null(p2))]
        def orth(v, w): return [a - ip(v, w) / ip(w, w) * b for a, b in zip(v, w)]
        a = orth(nrm_null(p1), t0); a = orth(a, c2); a = [x / mpmath.sqrt(ip(a, a)) for x in a]
        b = e2v
        ang = []
        for x, y in pts + [(p1, 'P1'), (p2, 'P2')]:
            ang.append((mpmath.atan2(ip(x, b), ip(x, a)), y, x))
        ang.sort(key=lambda z: z[0]); geo = [y for _, y, _ in ang]; vec = [x for _, _, x in ang]
        hits = []
        for rev in (False, True):
            g = geo[::-1] if rev else geo; vv = vec[::-1] if rev else vec
            for r in range(len(g)):
                if g[r:] + g[:r] == code: hits.append((rev, r, vv[r:] + vv[:r]))
        posA = [(k1 + 1 + t) % len(code) for t in range((k2 - k1 - 1) % len(code))]
        signs = set()
        for rev, r, vv in hits:
            sg = {ip(vv[k], e2v) > 0 for k in posA}
            if len(sg) != 1: return None
            signs |= sg
        if len(signs) != 1: return None
        return 1 if signs.pop() else -1

    def collapsed(s, c, sd, w, cw, exclude=()):
        """the triangle of my list with apex w that has collapsed when the circle cw passes through w: both of its base vertices are
        at w; the other crossings of cw with the two circles of w are identified by their sides and must not be base vertices"""
        cand = [t for t in s.col.triangles(c, sd) if t['apex'] == w]
        if len(cand) <= 1: return cand[0] if cand else None
        remaining = set(); near = lambda q, r: max(abs(a - b) for a, b in zip(nrm_null(q), nrm_null(r))) < mpmath.mpf(10) ** -15
        for x in s.AR.X[w]:
            pts = s.crossings(cw, s.cv[x])
            if pts is None: return None
            far = [q for q in pts if not near(q, s.V[w])]
            if len(far) != 1: return None
            q = far[0]; cands = [v for v in s.C(c) if x in s.AR.X[v]]
            prev = [T for T in exclude if near(q, s.V[T['apex']])]
            if prev:                                    # the other crossing is the point of the triangle collapsed before: its base vertex on x
                n = len(s.C(c)); T = prev[0]; remaining |= {v for v in (s.C(c)[T['base']], s.C(c)[(T['base'] + 1) % n]) if x in s.AR.X[v]}; continue
            good = [v for v in cands if all((ip(q, s.code[k]) < 0) == (s.AR.S[(v, k)] == 1) for k in range(6) if k not in (c, x))]
            if len(good) != 1: return None
            remaining.add(good[0])
        n = len(s.C(c)); col = [t for t in cand if not ({s.C(c)[t['base']], s.C(c)[(t['base'] + 1) % n]} & remaining)]
        return col[0] if len(col) == 1 else None

    def crossings(s, c, y):
        """the two common points of the circles c, y (future null vectors) or None"""
        # points p = a e + b f + g n with <p,c> = <p,y> = 0, <p,p> = 0: parametrise the plane {<p, c> = <p, y> = 0}
        M = mpmath.matrix([[c[0], c[1], c[2], -c[3]], [y[0], y[1], y[2], -y[3]]])
        # basis of the kernel (2-dim)
        ker = []
        for drop in itertools.combinations(range(4), 2):
            keep = [j for j in range(4) if j not in drop]
            Ms = mpmath.matrix([[M[i, j] for j in keep] for i in range(2)])
            if abs(mpmath.det(Ms)) > EPS:
                for d0 in drop:
                    rhs = mpmath.matrix([-M[i, d0] for i in range(2)]); sol = mpmath.lu_solve(Ms, rhs)
                    x = [mpmath.mpf(0)] * 4; x[d0] = mpmath.mpf(1)
                    for n_, j in enumerate(keep): x[j] = sol[n_]
                    ker.append(x)
                break
        u, w = ker
        a, b, cc = ip(u, u), 2 * ip(u, w), ip(w, w); disc = b * b - 4 * a * cc
        if disc <= 0: return None
        out = []
        for sg in (1, -1):
            if abs(a) > EPS:
                lam = (-b + sg * mpmath.sqrt(disc)) / (2 * a); p = lin(lam, u, 1, w)
            else:
                lam = -cc / b if sg == 1 else None
                if lam is None: continue
                p = lin(1, u, lam, w) if False else lin(lam, w, 1, u)
            if p[3] < 0: p = [-x for x in p]
            out.append(p)
        return out


def run(lines, seed, log, limits=True):
    rng = random.Random(seed); ids = [int(l.split()[0]) for l in lines]; codes = arr.read_codes(DATA, ids)
    st = collections.Counter(); seen_ev = collections.Counter()
    for l in lines:
        i = int(l.split()[0])
        try: D = DW.Drawing(l, codes[i])
        except Exception as ex: st['drawing failed'] += 1; continue
        S = Sim(D); R = CV.Arr(S.A); any_cs = False
        for c in range(6):
            for sd in (0, 1):
                if S.col.admissible(c, sd): continue
                any_cs = True; st['admissible (c, s)'] += 1
                out = S.run(c, sd, rng)
                if 'error' in out:
                    st['ERROR ' + out['error'].split(':')[0] + (' VIOLATION' if out.get('violation') else '')] += 1
                    if out.get('violation'): log(f'{i} c {c} s {sd}: {out["error"]}')
                    continue
                T1, T2 = out['T1'], out['T2']
                pairs = S.col.pairs(c, sd)
                if not any({a['base'], b['base']} == {T1['base'], T2['base']} for a, b in pairs): st['PAIR NOT IN MY LIST'] += 1; log(f'{i} c {c} s {sd}: pair not in my list'); continue
                mine = S.col.events(c, sd, T1, T2)
                rt = {t[1][2]: t for t in CV.triangles(R, c, sd)}; repo = CV.events(R, c, sd, rt[T1['base']], rt[T2['base']])
                for dr, (name, *rest) in ((d, v) for d, v in out['res'].items()):
                    if name == 'error': st['step 3: ' + rest[0]] += 1; continue
                    idx = 0 if dr == out['dirA'] else 1
                    st['events'] += 1; seen_ev[name[0]] += 1
                    if name not in mine[idx]: st['EVENT NOT IN MY LIST'] += 1; log(f'{i} c {c} s {sd} {T1["circles"]} {T2["circles"]} dir {dr}: {name} not in my list {mine[idx]}')
                    if name not in repo[idx]: st['EVENT NOT IN THE REPOSITORY LIST'] += 1; log(f'{i} c {c} s {sd} {T1["circles"]} {T2["circles"]} dir {dr}: {name} not in the repository list {repo[idx]}')
                    if name in mine[1 - idx] and name not in mine[idx]: st['event of the other direction'] += 1
                    if limits and name[0] in ('tri', 'tan'):
                        r = limit_check(S, c, out, name, rest[1], rng); st.update(r['stat'])
                        for msg in r['msgs']: log(f'{i} c {c} s {sd} {T1["circles"]} {T2["circles"]} {name}: {msg}')
                        r = limit_check(S, c, out, None, rest[2], rng); st.update({'between: ' + k: v for k, v in r['stat'].items()})
                        for msg in r['msgs']: log(f'{i} c {c} s {sd} {T1["circles"]} {T2["circles"]} between: {msg}')
        st['drawings'] += 1; st['drawings with an admissible side'] += any_cs
        if st['drawings'] % 25 == 0: log('progress ' + str(dict(st)) + ' events ' + str(dict(seen_ev)))
    return st, seen_ev


# ---------------------------------------------------------------- the constraints at a limit position
def limit_check(S, c, out, ev, cpos, rng):
    """cpos: the moving circle at the position (Lorentz vector, side convention of c_s).  ev = None: a position between step 2 and the event"""
    st = collections.Counter(); msgs = []
    T1, T2 = out['T1']['circles'], out['T2']['circles']
    if T1 == T2 or (ev and ev[0] == 'tri' and ev[1] in (T1, T2)):
        st['limit: pair with equal circles or coaxal event (no certificate accepted)'] += 1; return {'stat': st, 'msgs': msgs}
    used = set(T1) | set(T2) | (set(ev[1]) if ev else set())
    free = [x for x in range(6) if x not in used]
    if not free: st['limit: all six circles in the equations (no certificate possible)'] += 1; return {'stat': st, 'msgs': msgs}
    z5 = rng.choice(free); rest = [x for x in range(6) if x != z5]; rng.shuffle(rest)
    p = [None] * 6; p[z5] = 5
    for n_, x in enumerate(rest): p[x] = n_
    vec = dict(S.cv); vec[c] = list(cpos)            # the moved circle: side s is {<p, cpos> < 0}; out['csign'] relates it to the disc of the code
    # write the limit in the frame
    try: F = LimitFrame(vec, S, c, p, out)
    except ValueError as ex: st['limit: ' + str(ex)] += 1; return {'stat': st, 'msgs': msgs}
    st['limit positions'] += 1
    # the equations
    eqs = [T1, T2] + ([ev[1]] if ev and ev[0] == 'tri' else [])
    for T in eqs:
        v = F.QX(tuple(sorted(p[x] for x in T)), tuple(sorted(p[x] for x in T)))
        if abs(v) > mpmath.mpf(10) ** -25 * F.scale: msgs.append(f'equation of {T} does not hold: {mpmath.nstr(v, 5)}'); st['LIMIT EQUATION FAILS'] += 1
    if ev and ev[0] == 'tan':
        T, y = ev[1], ev[2]; z = next(z for z in range(6) if z not in T and p[z] != 5)
        v = F.QX(tuple(sorted(p[x] for x in T)), tuple(sorted(p[x] for x in (c, y, z))))
        if abs(v) > mpmath.mpf(10) ** -25 * F.scale: msgs.append('tangency equation does not hold'); st['LIMIT EQUATION FAILS'] += 1
    # minors: the limit lies in an open chamber
    nh = [mpmath.sqrt(sum(x * x for x in h)) for h in F.Hn]
    mn = min(abs(mpmath.det(mpmath.matrix([F.Hn[r] for r in Sx]))) / (nh[Sx[0]] * nh[Sx[1]] * nh[Sx[2]] * nh[Sx[3]]) for Sx in itertools.combinations(range(6), 4))
    st['limit: smallest normalised minor < 1e-6'] += mn < mpmath.mpf(10) ** -6
    if mn < mpmath.mpf(10) ** -25: st['LIMIT ON A WALL OF THE CHAMBER'] += 1; msgs.append(f'normalised minor {mpmath.nstr(mn, 5)}')
    # candidate cases (order, tau) of my enumeration whose closed rows hold
    B = CS.relabel(S.A, p); P_, non = CS.pair_data(B); G = CS.geo(F.order)
    fours = [e for e, ((v1, s1), (v2, s2)) in sorted(P_.items()) if all(s1[k] != s2[k] for k in s1)]
    tr = CS.orient_triples(B) if CS.coherent(B) else None
    good = []
    for bits in itertools.product(('fwd', 'bwd'), repeat=len(fours)):
        cs = CS.describe(B, P_, non, G, F.tau, dict(zip(fours, bits)))
        if cs is None: continue
        if tr is not None:
            vals = {w * F.tau[cc] * F.tau[a] * F.tau[b] * F.tau[d] * CS.minor_sign(G.F, (cc, a, b, d)) for cc, (a, b, d), w in tr}
            if len(vals) > 1: continue
        worst = min(sg * F.QX(a, b) / F.scale for sg, a, b in cs['lin'])
        good.append((worst, bits, cs))
    if not good: st['LIMIT: NO CASE OF THE ENUMERATION'] += 1; msgs.append('no case with this order and tau'); return {'stat': st, 'msgs': msgs}
    good.sort(key=lambda x: -x[0]); worst, bits, cs = good[0]
    if worst < -mpmath.mpf(10) ** -20: st['LIMIT VIOLATES THE ROWS OF EVERY CASE'] += 1; msgs.append(f'rows negative: {mpmath.nstr(worst, 5)}'); return {'stat': st, 'msgs': msgs}
    st['limit: case found'] += 1
    # the terms of the case at the limit and their vanishing on V0
    try: Bq = CC.run_equations(p, c, T1, T2, ev)
    except CC.Bad as ex: st['limit: ' + str(ex)] += 1; return {'stat': st, 'msgs': msgs}
    TS = CC.TermSet(F.order, cs, Bq)
    terms = []
    linrows = sorted(cs['lin'])
    for r1, r2 in itertools.combinations_with_replacement(linrows, 2): terms.append(('L', (r1, r2)))
    inside = [t for t in TRI if cs['side'][t] == -1]
    for a, b in itertools.combinations(TRI, 2):
        sh = tuple(sorted(set(a) & set(b)))
        if (len(sh) == 2 and sh in cs['cross']) or (a in inside and b in inside): terms.append(('D', a, b))
        if len(sh) == 2 and sh in cs['non']: terms.append(('N', a, b))
    for (x, cx, pp, cp, rr, cr) in TS.arcs: terms.append(('A', 1, x, cx, pp, cp, rr, cr)); terms.append(('A', 2, x, cx, pp, cp, rr, cr))
    p0 = CC.PRIMES[2]
    small_nz = None; big_z = None
    for t in terms:
        val = F.term(t, TS)
        if val < -mpmath.mpf(10) ** -35: st['LIMIT TERM NEGATIVE ' + t[0]] += 1; msgs.append(f'term {t} negative: {mpmath.nstr(val, 5)}'); continue
        st['limit terms'] += 1
        zero = term_vanishes(TS, t, p0) if val < mpmath.mpf(10) ** -8 else False
        if zero:
            st['limit terms that vanish on V0'] += 1; big_z = val if big_z is None else max(big_z, val)
            if val > mpmath.mpf(10) ** -35: st['LIMIT: TERM THAT VANISHES ON V0 IS NOT 0'] += 1; msgs.append(f'term {t} vanishes on V0 but is {mpmath.nstr(val, 5)}')
        else:
            st['limit terms not vanishing on V0'] += 1; small_nz = val if small_nz is None else min(small_nz, val)
            if val < mpmath.mpf(10) ** -35: st['LIMIT: TERM = 0 BUT NOT IDENTICALLY 0 ON V0 ' + t[0]] += 1; msgs.append(f'term {t} is {mpmath.nstr(val, 5)} but not identically 0 on V0')
    if small_nz is not None:
        for lim in (8, 12, 16, 20, 25):
            st[f'limit: smallest nonvanishing term < 1e-{lim}'] += small_nz < mpmath.mpf(10) ** -lim
    return {'stat': st, 'msgs': msgs}


def term_vanishes(TS, t, p):
    """does the term vanish identically on V0 (for all gaps)?  Three random points modulo p: a nonzero value proves that it does not."""
    ev = CC.Evaluator(TS, p); ch = CC.Chart([[int(a == j) for j in range(3)] for a in range(3)] + [[0, 0, 0]])     # g = (x0, x1, x2, 1)
    for _ in range(3):
        v = [CC.RNG.randrange(1, p) for _ in range(3)]; ev.setup(ch, v)
        if ev.tval(t, ((0, 0, 0), (0, 0, 0))) != 0: return False
    return True


class LimitFrame:
    """a configuration of six circles (Lorentz vectors, high precision) in the frame of the gauge p"""
    def __init__(s, vec, S, c, p, out):
        s.p = p; inv = {p[k]: k for k in range(6)}
        H = {k: [vec[k][0], vec[k][1], vec[k][2], -vec[k][3]] for k in range(6)}
        Hp = [H[inv[i]] for i in range(6)]; M4 = mpmath.matrix([[Hp[i][a] for i in range(4)] for a in range(4)])
        al = mpmath.lu_solve(M4, mpmath.matrix(Hp[4])); be = mpmath.lu_solve(M4, mpmath.matrix(Hp[5]))
        A = mpmath.matrix([[al[i] * Hp[i][a] for a in range(4)] for i in range(4)])
        vals = [be[i] / al[i] for i in range(4)]; allv = [mpmath.mpf(0)] + vals
        sym = sorted(range(5), key=lambda t: allv[t])
        if min(abs(allv[sym[t + 1]] - allv[sym[t]]) for t in range(4)) < mpmath.mpf(10) ** -25: raise ValueError('two equal numbers')
        s.order = tuple(sym); s.g = [allv[sym[t + 1]] - allv[sym[t]] for t in range(4)]
        Ai = A ** -1; Jm = mpmath.diag([1, 1, 1, -1]); Q = Ai.T * Jm * Ai; s.Q = [[Q[i, j] for j in range(4)] for i in range(4)]
        mu = [al[0], al[1], al[2], al[3], 1, 1]
        # the disc of the code of circle k: <p, sigma_k c_k> < 0; for the moved circle the side s is negative for vec[c]
        sig = {k: S.D.sigma[k] for k in range(6)}
        tau = []
        for i in range(6):
            k = inv[i]
            if k == c: sgk = out['csign']
            else: sgk = sig[k]
            tau.append(-sgk * (1 if mu[i] > 0 else -1))
        s.fut = 1
        if tau[0] == -1: tau = [-t for t in tau]; s.fut = -1
        s.tau = tuple(tau); s.F = FR.Frame(s.order)
        s.X = {t: [FR.peval(pp, s.g) for pp in s.F.X[t]] for t in TRI}
        s.Hn = [[FR.peval(pp, s.g) for pp in row] for row in s.F.H]
        s.scale = 1 + max(abs(s.QX(t, t)) for t in TRI)
        s.qv = [s.Q[a][b] for a in range(4) for b in range(a, 4)]; s.qn = {}; s.qmax = max(abs(x) for x in s.qv)

    def QX(s, a, b):
        x, y = s.X[a], s.X[b]; return sum(s.Q[i][j] * x[i] * y[j] for i in range(4) for j in range(4))

    def QXn(s, a, b):
        """Q(X_a, X_b) / (|X_a| |X_b| max |Q_ij|): of size at most 4 for all a, b"""
        k = (a, b) if a <= b else (b, a)
        if k not in s.qn:
            na = mpmath.sqrt(sum(x * x for x in s.X[k[0]])); nb = mpmath.sqrt(sum(x * x for x in s.X[k[1]]))
            s.qn[k] = s.QX(*k) / (na * nb * s.qmax)
        return s.qn[k]

    def term(s, t, TS):
        val = 0
        for cf, f1, f2 in TS.factors(t): val += cf * s.QXn(*f1) * s.QXn(*f2)
        return val


if __name__ == '__main__':
    if os.path.exists(sys.argv[1]): lines = open(sys.argv[1]).readlines(); seed = int(sys.argv[2])
    else: n, seed = int(sys.argv[1]), int(sys.argv[2]); lines = DW.read_lines(n, seed)
    random.Random(seed).shuffle(lines)
    st, ev = run(lines, seed, lambda x: print(x, flush=True))
    print('RESULT', dict(st)); print('EVENTS', dict(ev))
