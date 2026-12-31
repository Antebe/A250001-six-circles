"""Independent checker for Lorentz final-polynomial certificates (proofs/lorentz/N_id.json.gz).

Proof scheme.  For a realisation, let c_k (unit spacelike, disk = {<p,c_k> < 0}) and p_v (future null vectors of the
vertices) be vectors in R^{3,1}.  Atoms: brackets [e1 e2 e3 e4] (4x4 determinants, e1<e2<e3<e4) and inner products
<e,f>.  Their signs (up to one global orientation for brackets) are fixed by the arrangement:
  base bracket signs: bfp_signs.known_signs (rules R1, R2);  inner products: <p_u,p_v> < 0 (u != v), <p,p> = 0,
  <p_a,c_k> = 0 / < 0 / > 0 (on / inside / outside C_k), <c_k,c_k> = 1, <c_i,c_j> >= 1 nested, <= -1 disjoint.
Identity (Cramer):  for any five elements X = (x_0..x_4) and any y:  sum_i (-1)^i [X \\ x_i] <x_i, y> = 0.
  * sign step: all terms but one have known sign, the nonzero ones all of one sign s -> that term has sign -s
    (or is 0 if all others are 0), which fixes the one unknown atom in it;
  * row: if T is the only term of its sign (or the unknown term with all others of one sign), then
    |T| = sum of the |others|, so log|T| > log|T'| for each other nonzero T' when there are >= 2 of them, '=' if 1.
  * extra rows (fam 3): log<c_k,c_k> = 0; log|<c_i,c_j>| < 0 crossing, > 0 non-crossing;
    log|[c_i c_j p_a p_b]| <= log|<p_a,p_b>|  (Cauchy-Binet, a,b the two points of C_i x C_j).
Sign-level certificate: after the steps, one identity has all its terms known, nonzero ones all of one sign (and
at least one nonzero): impossible for a sum equal to 0.
Certificate: rows with rational multipliers mu (>= 0 for inequalities) such that sum mu (plus - minus) = 0 and
sum over strict rows of mu > 0: then 0 = sum mu * (value) > 0, a contradiction.
usage: angdump3 N < ids | python3 lbfp_check.py   (reads N_id.json.gz or N_id.json; env CERTDIR: another folder than proofs/lorentz)
"""
import sys, os, gzip, json, itertools
from fractions import Fraction
sys.argv = sys.argv[:1]
import angle_cert3 as ac
from bfp_signs import known_signs

def check(A, cert, extra=()):
    N = A['N']; X = A['X']; S = A['S']; n = N + len(X)
    sig = {}
    for key, s in known_signs(A).items(): sig[('B',) + key] = s
    masks = {mk for (_, mk, _) in A['F']}
    crossing = {tuple(sorted(ij)) for ij in X.values()}
    def ip_base(e, f):
        if e >= N and f >= N: return 0 if e == f else -1
        if e < N and f >= N:
            v = f - N; return 0 if e in X[v] else (-1 if S[(v, e)] == 1 else 1)
        if e == f: return 1
        if (e, f) in crossing: return None
        q = {((mk >> e) & 1, (mk >> f) & 1) for mk in masks}
        return 1 if ((1, 1) in q and (0, 0) in q) else -1
    for e in range(n):
        for f in range(e, n):
            s = ip_base(e, f)
            if s is not None: sig[('I', e, f)] = s
    for a, v in extra:
        a = tuple(a)
        okI = a[0] == 'I' and len(a) == 3 and a[2] < N and (a[1], a[2]) in crossing
        okB = a[0] == 'B' and len(a) == 5 and list(a[1:]) == sorted(set(a[1:])) and all(0 <= t < n for t in a[1:])
        if not (okI or okB) or a in sig or v not in (-1, 0, 1): return f'bad branch atom {a}'
        sig[a] = v
    def B(t): t = tuple(sorted(t)); assert len(set(t)) == 4; return ('B',) + t
    def I(e, f): return ('I', min(e, f), max(e, f))
    def terms(Xs, y):
        Xs = sorted(Xs); assert len(set(Xs)) == 5 and all(0 <= e < n for e in Xs) and 0 <= y < n
        out = []
        for i in range(5):
            rest = Xs[:i] + Xs[i + 1:]
            out.append(((-1) ** i, B(rest), I(Xs[i], y)))
        return out
    def status(t):
        c, b, p = t; sb, sp = sig.get(b), sig.get(p)
        if sb == 0 or sp == 0: return 0
        if sb is None or sp is None: return None
        return c * sb * sp
    # replay sign steps
    for st in cert['steps']:
        T = terms(st['X'], st['y']); atom = tuple(st['atom']); atom = (atom[0],) + tuple(atom[1:])
        if atom in sig: return f'step on already known atom {atom}'
        ss = [status(t) for t in T]
        unk = [i for i in range(5) if ss[i] is None]
        if len(unk) != 1: return f'step {atom}: {len(unk)} unknown terms'
        u = unk[0]; c, b, p = T[u]
        if atom not in (b, p): return f'step {atom}: atom not in the unknown term'
        other = p if atom == b else b
        if sig.get(other) in (None, 0): return f'step {atom}: other atom of the term not known nonzero'
        nz = [ss[i] for i in range(5) if i != u and ss[i] != 0]
        if nz and any(x != nz[0] for x in nz): return f'step {atom}: other terms of mixed sign'
        need = 0 if not nz else -nz[0]
        val = need * c * sig[other] if need else 0
        if val != st['sign']: return f'step {atom}: forced {val}, claimed {st["sign"]}'
        sig[atom] = val
    if 'angle' in cert:
        # angle leaf: the signs of <c_i,c_j> (crossing pairs) known after the steps bound the crossing angles
        import angle_sign
        gs = [((i, j), sig[('I', i, j)]) for i, j in sorted(crossing) if ('I', i, j) in sig]
        rr = angle_sign.check(A, cert['angle'], gs)
        return 'OK (angle)' if rr is None else 'angle: ' + rr
    if 'contradiction' in cert:
        T = terms(cert['contradiction']['X'], cert['contradiction']['y']); ss = [status(t) for t in T]
        if any(x is None for x in ss): return 'contradiction identity has unknown terms'
        nz = [x for x in ss if x != 0]
        if not nz or any(x != nz[0] for x in nz): return 'contradiction identity is not one-signed'
        return 'OK (sign-level)'
    # rows
    acc = {}; strict_sum = Fraction(0)
    for r in cert['rows']:
        plus = sorted(tuple(a) for a in r['plus']); minus = sorted(tuple(a) for a in r['minus'])
        kind = r['kind']; mu = Fraction(r['mult'])
        if kind != 0 and mu < 0: return 'negative multiplier on an inequality'
        if r['fam'] == 1:
            T = terms(r['X'], r['y']); ss = [status(t) for t in T]
            def atoms(t): return sorted([t[1], t[2]])
            ib = [i for i in range(5) if atoms(T[i]) == plus]; ik = [i for i in range(5) if atoms(T[i]) == minus]
            if len(ib) != 1 or len(ik) != 1: return 'row terms not found in identity'
            ib, ik = ib[0], ik[0]
            unk = [i for i in range(5) if ss[i] is None]
            if len(unk) > 1: return 'row: 2 unknown terms'
            if unk:
                if unk[0] != ib: return 'row: unknown term is not the dominant one'
                oth = [ss[i] for i in range(5) if i != ib and ss[i] != 0]
                if not oth or any(x != oth[0] for x in oth): return 'row: other terms not of one sign'
            else:
                if ss[ib] in (None, 0): return 'row: dominant term zero'
                if sum(1 for i in range(5) if ss[i] == ss[ib]) != 1: return 'row: dominant term not alone on its side'
                oth = [ss[i] for i in range(5) if ss[i] != 0 and ss[i] != ss[ib]]
            if ss[ik] in (None, 0) or (unk == [] and ss[ik] == ss[ib]) or (unk and ss[ik] != oth[0]): return 'row: bad minor term'
            want = 1 if len(oth) >= 2 else 0
            if kind == 1 and want != 1: return 'row: strict claimed with a single other term'
            if kind == 0 and want != 0: return 'row: equality claimed with several other terms'
            if kind == 2: return 'row: fam 1 cannot be kind 2'
        elif r['fam'] == 3:
            pl = [a for a in plus if a != ('Z',)]; mi = [a for a in minus if a != ('Z',)]
            if kind == 0 and len(pl) == 1 and not mi and pl[0][0] == 'I' and pl[0][1] == pl[0][2] < N: pass
            elif kind == 1 and len(mi) == 1 and not pl and mi[0][0] == 'I' and mi[0][2] < N and (mi[0][1], mi[0][2]) in crossing: pass
            elif kind == 1 and len(pl) == 1 and not mi and pl[0][0] == 'I' and pl[0][2] < N and pl[0][1] != pl[0][2] and (pl[0][1], pl[0][2]) not in crossing: pass
            elif kind == 2 and len(pl) == 1 and len(mi) == 1 and pl[0][0] == 'I' and mi[0][0] == 'B':
                a, b = pl[0][1] - N, pl[0][2] - N; i, j = sorted(X[a])
                if sorted(X[b]) != [i, j] or a == b or mi[0][1:] != tuple(sorted((i, j, N + a, N + b))): return 'bad Cauchy-Binet row'
            elif kind == 1 and len(pl) == 2 and len(mi) == 2 and all(t[0] == 'I' and t[1] >= N and t[2] >= N for t in pl + mi):
                # Ptolemy: four vertices on one circle C_k; plus = the two diagonals, minus = two opposite sides
                vs = sorted({t[1] for t in pl + mi} | {t[2] for t in pl + mi})
                if len(vs) != 4: return 'bad Ptolemy row'
                ok = False
                for k, cyc in A['C'].items():
                    if all((v - N) in cyc for v in vs):
                        o = sorted(vs, key=lambda v: cyc.index(v - N)); a_, b_, c_, d_ = o
                        diag = sorted([I(a_, c_), I(b_, d_)])
                        sides = [sorted([I(a_, b_), I(c_, d_)]), sorted([I(a_, d_), I(b_, c_)])]
                        if sorted(pl) == diag and sorted(mi) in sides: ok = True
                if not ok: return 'bad Ptolemy row'
            else: return 'unrecognised fam-3 row'
        else: return f'family {r["fam"]} not supported by this checker'
        for a in plus:
            if tuple(a) != ('Z',): acc[tuple(a)] = acc.get(tuple(a), 0) + mu
        for a in minus:
            if tuple(a) != ('Z',): acc[tuple(a)] = acc.get(tuple(a), 0) - mu
        if kind == 1: strict_sum += mu
    if any(v != 0 for v in acc.values()): return 'multipliers do not cancel'
    if strict_sum <= 0: return 'no strict row with positive multiplier'
    return 'OK'

def covers(assigns):
    """do the partial assignments (dicts atom -> value) cover all value combinations?"""
    if any(len(a) == 0 for a in assigns): return True
    if not assigns: return False
    common = set.intersection(*[set(a) for a in assigns])
    for p in common:
        if all(covers([{k: v for k, v in a.items() if k != p} for a in assigns if a[p] == val]) for val in (-1, 0, 1)): return True
    return False

def check_any(A, cert):
    if not cert.get('hybrid'): return check(A, cert)
    assigns = []
    for lf in cert['leaves']:
        ex = [(tuple(a), v) for a, v in lf['extra']]
        r = check(A, lf['cert'], ex)
        if not r.startswith('OK'): return f'leaf {ex}: {r}'
        assigns.append(dict(ex))
    if not covers(assigns): return 'leaves do not cover all sign cases'
    return f'OK (hybrid, {len(assigns)} leaves)'

def load(f, d=os.environ.get('CERTDIR', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'proofs', 'lorentz'))):
    """f.gz (as in proofs/lorentz) or f"""
    return json.load(gzip.open(f'{d}/{f}.gz', 'rt') if os.path.exists(f'{d}/{f}.gz') else open(f'{d}/{f}'))

if __name__ == '__main__':
    for A in ac.blocks():
        try: cert = load(f"{A['N']}_{A['id']}.json")
        except FileNotFoundError: print(A['id'], 'no certificate'); continue
        print(A['id'], check_any(A, cert), flush=True)
