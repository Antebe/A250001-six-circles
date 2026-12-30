"""myterms: the term polynomials of a case, built independently (python-flint fmpz_mpoly in the gaps g0..g3).
A term is a list of NQ polynomials in g: its coefficients on the q-monomials (NQ = 55 quadratic, 220 cubic), q = (q00 q01 q02 q03 q11 q12 q13
q22 q23 q33), Q(x, y) = sum_{a<b} q_ab (x_a y_b + x_b y_a) + sum_a q_aa x_a y_a (the format of the certificates; see myframe)."""
import itertools, flint
CG = flint.fmpz_mpoly_ctx.get(('g0', 'g1', 'g2', 'g3'), 'lex')
G = CG.gens(); ONE = CG.from_dict({(0, 0, 0, 0): 1}); ZERO = CG.from_dict({})
PAIRS = [(a, b) for a in range(4) for b in range(a, 4)]
QQ = [(i, j) for i in range(10) for j in range(i, 10)]; QI = {m: n for n, m in enumerate(QQ)}
CC = [(i, j, k) for i in range(10) for j in range(i, 10) for k in range(j, 10)]; CI = {m: n for n, m in enumerate(CC)}

def planes(order):
    pos = {s: t for t, s in enumerate(order)}
    H = [[ONE if c == r else ZERO for c in range(4)] for r in range(4)] + [[ONE] * 4]
    row = []
    for s in (1, 2, 3, 4):
        lo, hi = sorted((pos[0], pos[s])); sg = 1 if pos[s] > pos[0] else -1; p = ZERO
        for t in range(lo, hi): p = p + sg * G[t]
        row.append(p)
    return H + [row]

def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

class CaseTerms:
    def __init__(self, order):
        self.H = planes(order); self.X = {}; self.cache = {}
        for t in itertools.combinations(range(6), 3):
            rows = [self.H[i] for i in t]
            self.X[t] = [(-1) ** l * det3([[r[c] for c in range(4) if c != l] for r in rows]) for l in range(4)]
    def qrow(self, x, y):
        return [x[a] * y[a] if a == b else x[a] * y[b] + x[b] * y[a] for a, b in PAIRS]
    def lin(self, s, a, b):
        return [s * c for c in self.qrow(self.X[tuple(a)], self.X[tuple(b)])]
    @staticmethod
    def prod2(A, B):
        """(A.q)(B.q) -> 55 coefficients"""
        out = [ZERO] * 55
        for i in range(10):
            if A[i].is_zero(): continue
            for j in range(10):
                if B[j].is_zero(): continue
                n = QI[(min(i, j), max(i, j))]; out[n] = out[n] + A[i] * B[j]
        return out
    @staticmethod
    def prod3(A, F):
        out = [ZERO] * 220
        for a in range(10):
            if A[a].is_zero(): continue
            for n, (i, j) in enumerate(QQ):
                if F[n].is_zero(): continue
                m = CI[tuple(sorted((a, i, j)))]; out[m] = out[m] + A[a] * F[n]
        return out
    def term(self, t):
        """the term polynomials (list) of a term descriptor; the descriptor's VALIDITY is checked elsewhere (check_terms.valid)"""
        import json
        key = json.dumps(t)
        if key in self.cache: return self.cache[key]
        k = t[0]
        if k == 'L': r = self.prod2(self.lin(*t[1]), self.lin(*t[2]))
        elif k in ('D', 'N'):
            P, R = self.X[tuple(t[1])], self.X[tuple(t[2])]
            pr = self.qrow(P, R); pp = self.qrow(P, P); rr = self.qrow(R, R)
            d = [x - y for x, y in zip(self.prod2(pr, pr), self.prod2(pp, rr))]
            r = d if k == 'D' else [-x for x in d]
        elif k == 'A':
            w = t[1]; (x, cx), (p, cp), (q, cq) = [(tuple(v[0]), v[1]) for v in t[2:5]]
            X, P, R = [[c * v for v in self.X[tt]] for tt, c in ((x, cx), (p, cp), (q, cq))]          # the signed vectors X', P', R'
            pr = self.qrow(P, R); xp = self.qrow(X, P); xr = self.qrow(X, R)
            if w == 1: r = [a - b for a, b in zip(self.prod2(pr, xr), self.prod2(self.qrow(R, R), xp))]      # Q(P',R')Q(X',R') - Q(R',R')Q(X',P')
            else: r = [a - b for a, b in zip(self.prod2(pr, xp), self.prod2(self.qrow(P, P), xr))]           # Q(P',R')Q(X',P') - Q(P',P')Q(X',R')
        elif k == 'R':
            X = self.X[tuple(t[1])]; Z = [CG.from_dict({(0, 0, 0, 0): z}) if z else ZERO for z in t[2]]
            xz = self.qrow(X, Z); r = [a - b for a, b in zip(self.prod2(xz, xz), self.prod2(self.qrow(X, X), self.qrow(Z, Z)))]
        elif k == 'S':
            Z = [CG.from_dict({(0, 0, 0, 0): z}) if z else ZERO for z in t[1]]; r = self.prod2(Z, Z)
        elif k == 'C':
            r = self.prod3(self.lin(*t[1]), self.term(t[2]))
        else: raise ValueError('term kind not supported: ' + str(k))
        self.cache[key] = r
        return r
