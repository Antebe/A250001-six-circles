"""check.py -- my own checker for the certificates of the class 'lorentz' (paper, Section 8), written from the
mathematics of the paper; it uses no code of the repository.

A certificate is a list of leaves; each leaf = (branch assumptions, steps, terminal).
  branch assumptions: signs (-1, 0, +1) of atoms that are not known from the map; the leaves must cover all cases.
  steps: deductions of new signs from identities (d) of Lemma 8.1:
        for a 5-set X = {x0 < ... < x4} and an element y:  sum_r (-1)^r [X - x_r] <x_r, y> = 0.
     If all terms but one have known sign, the known non-zero ones all of one sign s, then the remaining term has
     sign -s (0 if there is no non-zero known term), which fixes its unknown atom if the other atom is known != 0.
  terminal, either
     'contradiction': an identity whose terms are all known, at least one non-zero, all non-zero of one sign; or
     'rows': linear relations between x_a = log|a| with rational multipliers mu (>= 0 for > and >=) such that
        sum mu * row = 0 identically and the sum of mu over strict rows is > 0.  Rows:
        fam 1 (identity): term T+ stands alone against the others (T+ is the only term of its sign, or T+ is the
              only unknown term and the others are of one sign); T- is another non-zero term;
              log|T+| - log|T-|  > 0 if >= 2 other terms are non-zero,  = 0 if exactly one;
        fam 3:  log <c_k,c_k> = 0;  log|<c_i,c_j>| < 0 (crossing);  log|<c_i,c_j>| > 0 (not crossing);
              log|<p_a,p_b>| - log|[c_i c_j p_a p_b]| >= 0 (a, b the crossings of i, j; Lemma 8.1(f));
              log|<p_a,p_c>| + log|<p_b,p_d>| - log|<p_a,p_b>| - log|<p_c,p_d>| > 0 (and with ad, bc),
              a, b, c, d in this cyclic order on one circle (Lemma 8.1(e)).
     Every atom of a row with mu != 0 must be shown to be non-zero in the leaf (otherwise its log is undefined).
Base signs: signs.base_signs(arrangement, sigma) (my derivation); the certificates are written for sigma = -1;
a certificate valid for one sigma is a proof (the reflection x1 -> -x1 changes the sign of every bracket and of no
inner product, see REVIEW.md).
usage: check.py N SIGMA CERTDIR ID...   or  check.py N SIGMA CERTDIR -  (ids from stdin)
"""
import sys, os, gzip, json
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import arr, signs

SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; DATA = SIX + '/check/work/data'


class Bad(Exception):
    pass


def need(c, msg):
    if not c:
        raise Bad(msg)


class Leaf:
    def __init__(self, R, base):
        self.R, self.N, self.n = R, R.N, R.N + R.V
        self.sg = dict(base)

    def atom(self, a):
        """canonical atom from JSON, else Bad"""
        need(isinstance(a, list) and len(a) >= 1, 'atom format')
        if a[0] == 'Z':
            need(len(a) == 1, 'Z atom'); return ('Z',)
        need(all(isinstance(t, int) and not isinstance(t, bool) for t in a[1:]), 'atom entries')
        if a[0] == 'B':
            need(len(a) == 5, 'bracket length')
            e = a[1:]
            need(all(0 <= t < self.n for t in e) and all(e[t] < e[t + 1] for t in range(3)), 'bracket not sorted/in range')
            return ('B',) + tuple(e)
        if a[0] == 'I':
            need(len(a) == 3, 'ip length')
            need(0 <= a[1] <= a[2] < self.n, 'ip not canonical/in range')
            return ('I', a[1], a[2])
        raise Bad('unknown atom type')

    def terms(self, X, y):
        need(isinstance(X, list) and len(X) == 5 and all(isinstance(t, int) for t in X), 'identity X')
        need(isinstance(y, int) and 0 <= y < self.n, 'identity y')
        xs = sorted(X)
        need(len(set(xs)) == 5 and all(0 <= t < self.n for t in xs), 'identity X distinct/in range')
        out = []
        for r in range(5):
            br = ('B',) + tuple(xs[:r] + xs[r + 1:])
            ip = ('I', min(xs[r], y), max(xs[r], y))
            out.append(((-1) ** r, br, ip))
        return out

    def tsign(self, t):
        c, b, p = t
        sb, sp = self.sg.get(b), self.sg.get(p)
        if sb == 0 or sp == 0:
            return 0
        if sb is None or sp is None:
            return None
        return c * sb * sp

    def step(self, st):
        T = self.terms(st['X'], st['y'])
        a = self.atom(st['atom'])
        need(a[0] in 'BI', 'step atom type')
        need(a not in self.sg, 'step on a known atom')
        need(st['sign'] in (-1, 0, 1), 'step sign value')
        s = [self.tsign(t) for t in T]
        unk = [r for r in range(5) if s[r] is None]
        need(len(unk) == 1, 'step: number of unknown terms is %d' % len(unk))
        u = unk[0]
        c, b, p = T[u]
        need(a in (b, p), 'step: atom not in the unknown term')
        other = p if a == b else b
        need(self.sg.get(other) in (-1, 1), 'step: other atom not known non-zero')
        nz = {s[r] for r in range(5) if r != u and s[r] != 0}
        need(len(nz) <= 1, 'step: known terms of both signs')
        tval = -nz.pop() if nz else 0
        val = tval * c * self.sg[other]
        need(val == st['sign'], 'step: deduced %d, certificate says %s' % (val, st['sign']))
        self.sg[a] = val

    def contradiction(self, ct):
        T = self.terms(ct['X'], ct['y'])
        s = [self.tsign(t) for t in T]
        need(all(x is not None for x in s), 'contradiction: unknown term')
        nz = {x for x in s if x != 0}
        need(len(nz) == 1, 'contradiction: identity not one-signed (or all zero)')

    def rows(self, rows, stats):
        acc = {}
        strict = Fraction(0)
        nonzero = set(a for a, v in self.sg.items() if v in (-1, 1))
        used = []
        for r in rows:
            plus = [self.atom(a) for a in r['plus']]
            minus = [self.atom(a) for a in r['minus']]
            kind = r['kind']
            need(kind in (0, 1, 2), 'row kind')
            mu = Fraction(str(r['mult']))
            if kind != 0:
                need(mu >= 0, 'negative multiplier on an inequality')
            fam = r.get('fam')
            if fam == 1:
                T = self.terms(r['X'], r['y'])
                pairs = [sorted([t[1], t[2]]) for t in T]
                ip_ = [q for q in range(5) if pairs[q] == sorted(plus)]
                im_ = [q for q in range(5) if pairs[q] == sorted(minus)]
                need(len(plus) == 2 and len(minus) == 2 and len(ip_) == 1 and len(im_) == 1 and ip_ != im_, 'fam 1: terms')
                tp, tm = ip_[0], im_[0]
                s = [self.tsign(t) for t in T]
                unk = [q for q in range(5) if s[q] is None]
                if not unk:
                    need(s[tp] != 0, 'fam 1: dominant term zero')
                    need(all(s[q] != s[tp] for q in range(5) if q != tp), 'fam 1: dominant term not alone')
                    cnt = sum(1 for q in range(5) if q != tp and s[q] != 0)
                else:
                    need(unk == [tp], 'fam 1: unknown term other than the dominant one')
                    nz = {s[q] for q in range(5) if q != tp and s[q] != 0}
                    need(len(nz) == 1, 'fam 1: other terms not of one sign')
                    cnt = sum(1 for q in range(5) if q != tp and s[q] != 0)
                need(s[tm] not in (None, 0), 'fam 1: minor term not known non-zero')
                if kind == 1:
                    need(cnt >= 2, 'fam 1: strict with one other term')
                elif kind == 0:
                    need(cnt == 1, 'fam 1: equality with several other terms')
                # kind 2 (>=) is true in both cases
                nonzero.update(plus); nonzero.update(minus)
                used.append('id')
            elif fam == 3:
                pl = [a for a in plus if a != ('Z',)]
                mi = [a for a in minus if a != ('Z',)]
                N = self.N
                R = self.R
                if kind == 0 and len(pl) == 1 and not mi and pl[0][0] == 'I' and pl[0][1] == pl[0][2] < N:
                    nonzero.add(pl[0]); used.append('norm')
                elif kind == 1 and not pl and len(mi) == 1 and mi[0][0] == 'I' and mi[0][2] < N and (mi[0][1], mi[0][2]) in R.crossing:
                    used.append('cross<1')                       # atom must be shown non-zero elsewhere
                elif kind == 1 and len(pl) == 1 and not mi and pl[0][0] == 'I' and pl[0][1] < pl[0][2] < N and (pl[0][1], pl[0][2]) not in R.crossing:
                    nonzero.add(pl[0]); used.append('noncross>1')
                elif kind == 2 and len(pl) == 1 and len(mi) == 1 and pl[0][0] == 'I' and mi[0][0] == 'B':
                    e, f = pl[0][1], pl[0][2]
                    need(N <= e < f, 'CB: not two vertices')
                    a, b = e - N, f - N
                    i, j = R.on[a]
                    i, j = min(i, j), max(i, j)
                    need(sorted(R.pair_vertices[(i, j)]) == [a, b], 'CB: not the two crossings of one pair')
                    need(mi[0] == ('B', i, j, N + a, N + b), 'CB: wrong bracket')
                    nonzero.update([pl[0], mi[0]]); used.append('CB')
                elif kind == 1 and len(pl) == 2 and len(mi) == 2 and all(t[0] == 'I' and t[1] >= N and t[2] >= N for t in pl + mi):
                    vs = sorted({t[1] - N for t in pl + mi} | {t[2] - N for t in pl + mi})
                    need(len(vs) == 4, 'Ptolemy: not four vertices')
                    ok = False
                    for k in range(N):
                        if all(k in R.on[v] for v in vs):
                            o = sorted(vs, key=lambda v: R.order[k].index(v))
                            a, b, c, d = [N + v for v in o]
                            I = lambda x, y: ('I', min(x, y), max(x, y))
                            if sorted(pl) == sorted([I(a, c), I(b, d)]) and sorted(mi) in (sorted([I(a, b), I(c, d)]), sorted([I(a, d), I(b, c)])):
                                ok = True
                    need(ok, 'Ptolemy: not a valid Ptolemy row')
                    nonzero.update(pl + mi); used.append('Ptolemy')
                else:
                    raise Bad('fam 3: unknown row')
            else:
                raise Bad('row family %r' % (fam,))
            if mu != 0:
                for a in plus:
                    if a != ('Z',): acc[a] = acc.get(a, 0) + mu
                for a in minus:
                    if a != ('Z',): acc[a] = acc.get(a, 0) - mu
                if kind == 1:
                    strict += mu
        need(all(v == 0 for v in acc.values()), 'multipliers do not cancel')
        need(strict > 0, 'no strict row with positive multiplier')
        for r, kind_used in zip(rows, used):
            if Fraction(str(r['mult'])) != 0:
                for a in r['plus'] + r['minus']:
                    a = self.atom(a)
                    if a != ('Z',):
                        need(a in nonzero, 'atom %s of a row not shown non-zero' % (a,))
                stats[kind_used] = stats.get(kind_used, 0) + 1


def covers(assigns, fixed=None):
    """do the partial assignments (dicts atom -> value) cover every assignment of values -1, 0, 1?  (complete search)"""
    fixed = fixed or {}
    live = [a for a in assigns if all(fixed.get(k, v) == v for k, v in a.items())]
    if not live:
        return False
    for a in live:
        if all(k in fixed for k in a):
            return True
    a = live[0]
    k = next(k for k in a if k not in fixed)
    return all(covers(live, _fx(fixed, k, v)) for v in (-1, 0, 1))


def _fx(fixed, k, v):
    d = dict(fixed); d[k] = v; return d


def check_cert(R, cert, sigma=-1):
    base = signs.base_signs(R, sigma)
    leaves = cert['leaves'] if cert.get('hybrid') else [{'extra': [], 'cert': cert}]
    assigns = []
    stats = {'leaves': len(leaves), 'steps': 0, 'rows': 0, 'contradiction': 0}
    for L in leaves:
        lf = Leaf(R, base)
        ex = {}
        for a, v in L['extra']:
            a = lf.atom(a)
            need(a[0] in 'BI', 'branch atom type')
            need(v in (-1, 0, 1), 'branch value')
            need(a not in base, 'branch on an atom known from the map')
            need(a not in ex, 'atom twice in one leaf')
            ex[a] = v
        lf.sg.update(ex)
        c = L['cert']
        need('angle' not in c, 'angle leaves are not part of this class')
        for st in c.get('steps', []):
            lf.step(st)
        stats['steps'] += len(c.get('steps', []))
        if 'contradiction' in c:
            lf.contradiction(c['contradiction']); stats['contradiction'] += 1
        else:
            need(len(c.get('rows', [])) > 0, 'leaf without terminal')
            lf.rows(c['rows'], stats); stats['rows'] += len(c['rows'])
        assigns.append(ex)
    need(covers(assigns), 'the leaves do not cover all cases')
    stats['branch_atoms'] = len({a for ex in assigns for a in ex})
    return stats


def load(certdir, N, i):
    return json.load(gzip.open(os.path.join(certdir, f'{N}_{i}.json.gz'), 'rt'))


def main():
    N = int(sys.argv[1]); sigma = int(sys.argv[2]); certdir = sys.argv[3]
    ids = sys.argv[4:]
    if ids == ['-']:
        ids = sys.stdin.read().split()
    codes = arr.load_codes(f'{DATA}/arr_{N}.txt')
    for i in map(int, ids):
        try:
            cert = load(certdir, N, i)
        except FileNotFoundError:
            print(i, 'NO CERTIFICATE', flush=True); continue
        try:
            R = arr.Arr(codes[i])
            need(R.N == N, 'number of curves')
            need(cert.get('id') in (None, i) and cert.get('N') in (None, N), 'certificate for another arrangement')
            st = check_cert(R, cert, sigma)
            print(i, 'CONFIRMED', ' '.join(f'{k}={v}' for k, v in sorted(st.items())), flush=True)
        except Bad as e:
            print(i, 'REFUSED', e, flush=True)
        except (KeyError, TypeError, ValueError, IndexError) as e:
            print(i, 'REFUSED (malformed)', type(e).__name__, e, flush=True)


if __name__ == '__main__':
    main()
