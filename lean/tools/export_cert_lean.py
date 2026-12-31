"""export_cert_lean: convert product-relaxation certificates (proofs/prod/<id>.json.gz, format: check/first/prodverify.py) into Lean data
modules, checked by the Lean library ProdCheck (lean/ProdCheck/{Check,Box}.lean) with soundness proved in lean/CircleCount/ProdCert
(theorems ProdCert.checkStr_sound, ProdCert.checkBStr_sound; see lean/CERTS.md).

The JSON file is read as a stream (the largest certificates are well over 1 GB of JSON); a case by charts is buffered in a file.
Output: Lean modules whose only data is a string literal of integer tokens separated by blanks, followed by native_decide theorems.
Lists are written as '1 item' repeated and closed by '0'.

C<id>.lean (cases by cones; ProdCert.checkStr):
    cert  := 20251215 id  parts                                  (20251215: format tag)
    part  := perm[6]  cases
    case  := order[5] tau[6] nbits bits[nbits]  kind  body        kind 1: cones;  2: toric charts (body omitted: see B<id>.lean)
    cones := (1 cone)* 0  tree
    cone  := M[16] (row-major, M[t][j] = gap t in generator j)  entries  terms
    entry := 1 termindex mu[4] num den              (coefficient num/den; '0' closes the list)
    terms := (1 term)* 0,   term index = position in this list
    term  := 0 s1 a[3] b[3] s2 c[3] d[3]            L: (s1 Q(X_a, X_b)) (s2 Q(X_c, X_d))
           | 1 P[3] R[3]                            D: Q(P,R)^2 - Q(P,P) Q(R,R)
           | 2 P[3] R[3]                            N: -(D)
           | 3 w X[3] cx P[3] cp R[3] cr            A: nappe term
           | 4 X[3] z[4]                            R: signature term
           | 5 z[10]                                S: square term
    tree  := 1 k  (leaf: cone k of the case)  |  2 a b tree tree  (split of the edge a, b as subdiv.split; children: column a, resp. b,
             replaced by the midpoint)
The cone tree reproduces prodverify.covered (edge bisection rooted at the identity); Lean re-checks every split and every leaf.

B<id>.lean (cases by boxes in toric charts; ProdCert.checkBStr), grammar at export_boxes below.
S<id>.lean (cases by toric charts whose boxes carry tree certificates: split, cut, flip; ProdCert.checkSStr), grammar at export_trees below.

Cubic terms ('C') are not supported (they occur in 100854, which is not exported); boxes with a slack/frame certificate make their case
'status 2' (not checked).  Boxes with a tree certificate make their case 'status 2' in B<id>.lean; it is exported to S<id>.lean when the tree uses only the nodes
split, cut, flip, boxes and plain identities.

usage:
python3 export_cert_lean.py OUTDIR ID [ID ..]            cases by cones -> OUTDIR/C<id>.lean (none for a file with no such case)
python3 export_cert_lean.py --boxes OUTDIR MAXMB ID ..   cases by charts -> OUTDIR/B<id>.lean (skipped above MAXMB MB of data)
python3 export_cert_lean.py --trees OUTDIR MAXMB ID ..   cases by charts with tree certificates -> OUTDIR/S<id>.lean (--trees-split: one module per case)
python3 export_cert_lean.py --index OUTDIR               OUTDIR/All.lean: imports every module, one soundness corollary each
env CERTDIR (default proofs/prod).  OUTDIR is lean/CircleCount/ProdCert/Data (generated, not in git); see lean_certs.sh.
Prints one line per id: id, status (ok / partial / charts-only / boxes / no-boxes / trees / no-trees / skipped), counts, output size, time."""
import sys, os, json, gzip, glob, io, itertools, time
from fractions import Fraction
from math import lcm
sys.set_int_max_str_digits(0)                         # as prodverify.py: long coefficients

CERTDIR = os.environ.get('CERTDIR', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'proofs', 'prod'))
TAG = 20251215
DEC = json.JSONDecoder()
KIND = {'L': 0, 'D': 1, 'N': 2, 'A': 3, 'R': 4, 'S': 5}


class Stream:
    """pull parser over a text stream: values are decoded with json.raw_decode, large arrays are walked element by element"""
    def __init__(s, f): s.f = f; s.buf = ''; s.pos = 0; s.eof = False

    def fill(s, need):
        while len(s.buf) - s.pos < need and not s.eof:
            chunk = s.f.read(1 << 22)
            if not chunk: s.eof = True; break
            s.buf = s.buf[s.pos:] + chunk; s.pos = 0

    def peek(s):
        while True:
            s.fill(1)
            if s.pos >= len(s.buf): return ''
            c = s.buf[s.pos]
            if c in ' \t\r\n': s.pos += 1
            else: return c

    def expect(s, ch):
        c = s.peek()
        if c != ch: raise ValueError(f'expected {ch!r}, found {c!r}')
        s.pos += 1

    def value(s):
        s.peek(); need = 1 << 16
        while True:
            s.fill(need)
            try:
                v, end = DEC.raw_decode(s.buf, s.pos)
                if end < len(s.buf) or s.eof: s.pos = end; return v
            except ValueError:
                if s.eof: raise
            need = 2 * (len(s.buf) - s.pos) + (1 << 16)

    def obj(s):
        """iterate the keys of an object; the caller consumes each value"""
        s.expect('{')
        if s.peek() == '}': s.pos += 1; return
        while True:
            k = s.value(); s.expect(':'); yield k
            c = s.peek(); s.pos += 1
            if c == '}': return
            if c != ',': raise ValueError('bad object')

    def arr(s):
        """iterate the elements of an array; the caller consumes each element"""
        s.expect('[')
        if s.peek() == ']': s.pos += 1; return
        while True:
            yield None
            c = s.peek(); s.pos += 1
            if c == ']': return
            if c != ',': raise ValueError('bad array')

    def skip(s):
        """skip one value without building it (toric charts: may be huge)"""
        c = s.peek()
        if c in '{[':
            depth = 0; instr = False; esc = False
            while True:
                s.fill(1)
                if s.pos >= len(s.buf): raise ValueError('eof in skip')
                b = s.buf; i = s.pos; n = len(b)
                while i < n:
                    ch = b[i]; i += 1
                    if instr:
                        if esc: esc = False
                        elif ch == '\\': esc = True
                        elif ch == '"': instr = False
                    elif ch == '"': instr = True
                    elif ch in '{[': depth += 1
                    elif ch in '}]':
                        depth -= 1
                        if depth == 0: s.pos = i; return
                s.pos = i
        else: s.value()


def open_cert(i):
    fn = f'{CERTDIR}/{i}.json.gz'; pieces = sorted(glob.glob(fn + '.part[0-9][0-9]'))
    if os.path.exists(fn) or not pieces: raw = open(fn, 'rb')
    else:
        class Cat(io.RawIOBase):                      # the pieces of a split file, concatenated
            def __init__(s, ps): s.fs = [open(p, 'rb') for p in ps]; s.k = 0
            def readable(s): return True
            def readinto(s, b):
                while s.k < len(s.fs):
                    n = s.fs[s.k].readinto(b)
                    if n: return n
                    s.k += 1
                return 0
        raw = io.BufferedReader(Cat(pieces), 1 << 22)
    return io.TextIOWrapper(gzip.GzipFile(fileobj=raw), encoding='utf-8')


# ---- edge bisection of subdiv.split (re-checked in Lean; only the choice of the edge is taken from here)
def split(M, vsplit):
    cols = [[M[i][j] for i in range(4)] for j in range(4)]
    nrm = [[Fraction(x, sum(c)) for x in c] for c in cols]
    edges = list(itertools.combinations(range(4), 2))
    unit = [j for j in range(4) if sum(1 for x in cols[j] if x) == 1]
    if vsplit and len(unit) == 1: edges = [e for e in edges if unit[0] not in e]
    a, b = max(edges, key=lambda ab: sum((x - y) ** 2 for x, y in zip(nrm[ab[0]], nrm[ab[1]])))
    sa, sb = sum(cols[a]), sum(cols[b])
    mid = [x * sb + y * sa for x, y in zip(cols[a], cols[b])]
    from math import gcd
    g = 0
    for x in mid: g = gcd(g, x)
    mid = [x // g for x in mid]
    out = []
    for r in (a, b):
        c2 = [list(c) for c in cols]; c2[r] = mid
        out.append([[c2[j][i] for j in range(4)] for i in range(4)])
    return a, b, out


def cone_tree(Ms, vsplit):
    """tokens of the bisection tree whose leaves are cones of the case (as prodverify.covered), or None"""
    have = {}
    for k, M in enumerate(Ms): have.setdefault(tuple(map(tuple, M)), k)
    out = []
    def rec(M, depth):
        key = tuple(map(tuple, M))
        if key in have: out.extend((1, have[key])); return True
        if depth > 40: return False
        a, b, ch = split(M, vsplit); out.extend((2, a, b))
        return all(rec(c, depth + 1) for c in ch)
    I4 = [[int(i == j) for j in range(4)] for i in range(4)]
    return out if rec(I4, 0) else None


NUMS = []                                     # the list 'nums' of the file (numpack.py): the coefficient '#j' is its entry j; it precedes the parts


def coef(c):
    c = str(c); return str(NUMS[int(c[1:])]) if c[:1] == '#' else c


def tri(t):
    t = list(t)
    if len(t) != 3 or any(type(x) is not int for x in t): raise ValueError('bad triple')
    return t


def term_tokens(t):
    k = t[0]
    if k == 'L':
        (s1, a, b), (s2, c, d) = t[1], t[2]
        return [0, s1, *tri(a), *tri(b), s2, *tri(c), *tri(d)]
    if k in ('D', 'N'): return [KIND[k], *tri(t[1]), *tri(t[2])]
    if k == 'A':
        w = t[1]; (x, cx), (p, cp), (r, cr) = t[2], t[3], t[4]
        return [3, w, *tri(x), cx, *tri(p), cp, *tri(r), cr]
    if k == 'R':
        z = list(t[2]); assert len(z) == 4
        return [4, *tri(t[1]), *z]
    if k == 'S':
        z = list(t[1]); assert len(z) == 10
        return [5, *z]
    raise ValueError('unsupported term ' + str(k))


class Out:
    def __init__(s, f): s.f = f; s.n = 0
    def w(s, toks, nl=False):
        s.f.write(' '.join(map(str, toks))); s.f.write('\n' if nl else ' '); s.n += 1


def export(i, outdir, modprefix):
    NUMS[:] = []; st = Stream(open_cert(i)); stats = {'parts': 0, 'cases': 0, 'cases_cones': 0, 'cases_trees': 0, 'cones': 0, 'entries': 0, 'terms': 0,
                                        'kinds': {}, 'maxmu': 0, 'maxdigits': 0, 'den1': True, 'skipped_cubic': 0}
    body = os.path.join(outdir, f'.C{i}.body')
    vsplit = 0
    with open(body, 'w') as f:
        o = Out(f)
        def case(perm_unused):
            hdr = {}
            res = None
            for key in st.obj():
                if key == 'cones':
                    Ms = []; o.w([*hdr['order'], *hdr['tau'], len(hdr['bits']), *hdr['bits'], 1], nl=True)
                    for _ in st.arr():
                        M = None
                        for ck in st.obj():
                            if ck == 'M': M = st.value(); o.w([1] + [x for r in M for x in r], nl=True); Ms.append(M)
                            elif ck == 'cert':
                                assert M is not None, 'M must precede cert'
                                terms = {}; ne = 0
                                for _ in st.arr():
                                    term, mu, c = st.value()
                                    key_ = json.dumps(term)
                                    if key_ not in terms:
                                        if term[0] == 'C': raise ValueError('cubic term in a cone')
                                        terms[key_] = (len(terms), term_tokens(term))
                                        stats['kinds'][term[0]] = stats['kinds'].get(term[0], 0) + 1
                                    c = coef(c)
                                    num, den = (c.split('/') + ['1'])[:2]
                                    num = int(num); den = int(den)
                                    stats['den1'] &= den == 1; stats['maxdigits'] = max(stats['maxdigits'], len(str(abs(num))), len(str(den)))
                                    stats['maxmu'] = max([stats['maxmu']] + list(mu))
                                    o.w([1, terms[key_][0], *mu, num, den], nl=True); ne += 1
                                o.w([0], nl=True)
                                for _, (k, toks) in sorted(terms.items(), key=lambda kv: kv[1][0]): o.w([1, *toks], nl=True)
                                o.w([0], nl=True)
                                stats['cones'] += 1; stats['entries'] += ne; stats['terms'] += len(terms)
                            else: st.value()
                    o.w([0], nl=True)
                    tr = cone_tree(Ms, vsplit)
                    if tr is None: raise ValueError('cones do not form a bisection tree')
                    o.w(tr, nl=True)
                    res = 'cones'
                elif key == 'trees':
                    o.w([*hdr['order'], *hdr['tau'], len(hdr['bits']), *hdr['bits'], 2], nl=True)
                    st.skip(); res = 'trees'
                else: hdr[key] = st.value()
            stats['cases'] += 1; stats['cases_' + res] += 1
        def part_cases():
            for _ in st.arr(): o.w([1]); case(None)
            o.w([0], nl=True)
        top = {}
        for key in st.obj():
            if key == 'parts':
                for _ in st.arr():
                    o.w([1]); perm = None; got = False
                    for pk in st.obj():
                        if pk == 'perm':
                            perm = st.value(); o.w(perm if perm else list(range(6)), nl=True)
                        elif pk == 'cases':
                            if perm is None: raise ValueError('perm after cases')
                            part_cases(); got = True
                        else: st.value()
                    assert got
                    stats['parts'] += 1
                o.w([0], nl=True)
            elif key == 'cases':                         # one-part file: perm precedes cases in every stored file (checked)
                assert 'perm' in top, 'perm after cases'
                cur['perm'] = top['perm'] if top['perm'] else list(range(6))
                o.w([1]); o.w(cur['perm'], nl=True); part_cases(); o.w([0], nl=True); stats['parts'] += 1
            else:
                top[key] = st.value()
                if key == 'nums': NUMS[:] = top.pop(key)
                if key == 'vsplit': vsplit = int(top[key])
                if key == 'id' and top[key] != i: raise ValueError('id mismatch')
    if top.get('class') != 'prod': raise ValueError('class mismatch')
    if stats['cases_cones'] == 0:
        os.remove(body); return stats, None
    # assemble the Lean module
    mod = f'C{i}'; path = os.path.join(outdir, mod + '.lean')
    with open(path, 'w') as f:
        f.write(f'import ProdCheck.Check\n\n/-! Certificate {i} (proofs/prod/{i}.json.gz), exported by lean/tools/export_cert_lean.py.\n'
                f'parts {stats["parts"]}, cases {stats["cases"]} (by cones {stats["cases_cones"]}, by toric charts {stats["cases_trees"]}), '
                f'cones {stats["cones"]}, entries {stats["entries"]}, terms {stats["terms"]} -/\n\n'
                f'namespace {modprefix}\n\n/-- certificate {i} as integer tokens (grammar: lean/tools/export_cert_lean.py) -/\n'
                f'def data{i} : String := "{TAG} {i} ')
        with open(body) as b:
            while True:
                chunk = b.read(1 << 22)
                if not chunk: break
                f.write(chunk)
        f.write('"\n\n')
        f.write(f'/-- the summary (id, parts, cases, cases by cones, cones, entries) read back by the Lean parser -/\n'
                f'theorem summary{i} : ProdCert.summaryStr data{i} = [{i}, {stats["parts"]}, {stats["cases"]}, {stats["cases_cones"]}, {stats["cones"]}, {stats["entries"]}] := by\n  native_decide\n\n'
                f'/-- the identities of all cones, the bisection trees of the cases by cones -/\n'
                f'theorem check{i} : ProdCert.checkStr data{i} = true := by\n  native_decide\n\nend {modprefix}\n')
    os.remove(body)
    return stats, path


# ---- cases certified by boxes in toric charts ('trees'): module B<id>.lean, checked by ProdCert.checkBStr (lean/ProdCheck/Box.lean)
#   bcert := 20251216 id parts;  part := perm[6] cases;  case := order[5] tau[6] nbits bits[nbits] status [charts if status = 1]
#   status 1: every box has a plain identity;  2: some box has a certificate of another kind (slack, frame: not exported)
#   chart := par[4] boxes;  box := a[3] b[3] d[3] entries terms   (x_j = (a_j + b_j y_j) / d_j, d_j = lcm of the denominators of lo_j, hi_j)
#   entry := 1 termindex beta[3] k[3] num den ('0' closes);  terms as for cones
BTAG = 20251216


def write_bmodule(path, i, sfx, modprefix, comment, chunks, summary):
    """a module B<id><sfx>.lean: the string bdata<id><sfx> (the token stream: the strings and files of chunks) and its two theorems"""
    with open(path, 'w') as f:
        f.write(f'import ProdCheck.Box\n\n/-! Certificate {i} (proofs/prod/{i}.json.gz), {comment}, exported by lean/tools/export_cert_lean.py. -/\n\n'
                f'namespace {modprefix}\n\n/-- {comment} of certificate {i} as integer tokens (grammar: lean/tools/export_cert_lean.py) -/\n'
                f'def bdata{i}{sfx} : String := "{BTAG} {i} ')
        for c in chunks:
            if c.startswith('@'):
                with open(c[1:]) as b:
                    while True:
                        chunk = b.read(1 << 22)
                        if not chunk: break
                        f.write(chunk)
            else: f.write(c)
        f.write('"\n\n')
        f.write(f'/-- the summary (id, parts, cases by charts, cases checked, charts, boxes, entries) read back by the Lean parser -/\n'
                f'theorem bsummary{i}{sfx} : ProdCert.bsummaryStr bdata{i}{sfx} = {summary} := by\n  native_decide\n\n'
                f'/-- the identities of all boxes, the charts of every case -/\n'
                f'theorem bcheck{i}{sfx} : ProdCert.checkBStr bdata{i}{sfx} = true := by\n  native_decide\n\nend {modprefix}\n')


def export_boxes(i, outdir, modprefix, maxbytes=None, split=False):
    """split: one module B<id>_<n>.lean per case by charts (n counts the cases by charts of the file), each with the part structure
    of a one-case file (perm of its gauge); the size limit applies to one case"""
    NUMS[:] = []; st = Stream(open_cert(i)); stats = {'parts': 0, 'cases': 0, 'cases_ok': 0, 'cases_other': 0, 'charts': 0, 'boxes': 0, 'entries': 0,
                                        'terms': 0, 'kinds': {}, 'maxk': 0, 'maxdigits': 0, 'modules': []}
    body = os.path.join(outdir, f'.B{i}.body'); tmp = os.path.join(outdir, f'.B{i}.case'); cur = {'perm': None}
    with open(body, 'w') as f:
        o = Out(f)
        def box_entries(g, terms):
            ne = 0
            for _ in st.arr():
                term, beta, k, c = st.value()
                key_ = json.dumps(term)
                if key_ not in terms:
                    if term[0] == 'C': raise ValueError('cubic term')
                    terms[key_] = (len(terms), term_tokens(term)); stats['kinds'][term[0]] = stats['kinds'].get(term[0], 0) + 1
                c = coef(c); num, den = (c.split('/') + ['1'])[:2]
                stats['maxdigits'] = max(stats['maxdigits'], len(num), len(den)); stats['maxk'] = max([stats['maxk']] + list(k))
                g.w([1, terms[key_][0], *beta, *k, int(num), int(den)], nl=True); ne += 1
            g.w([0], nl=True)
            return ne
        def case():
            hdr = {}; status = 0; counts = {'charts': 0, 'boxes': 0, 'entries': 0, 'terms': 0}
            for key in st.obj():
                if key == 'trees':
                    status = 1
                    with open(tmp, 'w') as tf:
                        g = Out(tf)
                        for _ in st.arr():
                            par = None
                            for tk in st.obj():
                                if tk == 'par': par = st.value(); g.w([1, *par], nl=True)
                                elif tk == 'boxes':
                                    assert par is not None, 'par must precede boxes'
                                    for _ in st.arr():
                                        lo = hi = None; done = False
                                        for bk in st.obj():
                                            if bk == 'lo': lo = [Fraction(x) for x in st.value()]
                                            elif bk == 'hi': hi = [Fraction(x) for x in st.value()]
                                            elif bk == 'cert':
                                                if st.peek() != '[' or status != 1:
                                                    st.skip(); status = 2; continue
                                                den = [lcm(l.denominator, h.denominator) for l, h in zip(lo, hi)]
                                                a = [int(l * d) for l, d in zip(lo, den)]; b = [int((h - l) * d) for l, h, d in zip(lo, hi, den)]
                                                g.w([1, *a, *b, *den], nl=True)
                                                terms = {}; counts['entries'] += box_entries(g, terms)
                                                for _, (k_, toks) in sorted(terms.items(), key=lambda kv: kv[1][0]): g.w([1, *toks], nl=True)
                                                g.w([0], nl=True); counts['boxes'] += 1; counts['terms'] += len(terms); done = True
                                                if maxbytes and tf.tell() + (0 if split else o.f.tell()) > maxbytes: raise ValueError('above the size limit')
                                            else: st.value()
                                        if status == 1 and not done: raise ValueError('box without certificate')
                                    g.w([0], nl=True)
                                else: st.value()
                            counts['charts'] += 1
                        g.w([0], nl=True)
                elif key == 'cones': st.skip(); status = -1
                else: hdr[key] = st.value()
            if status <= 0: return False
            if split:
                n = stats['cases']; stats['cases'] += 1
                if status == 1:
                    stats['cases_ok'] += 1
                    for kk in counts: stats[kk] += counts[kk]
                else: stats['cases_other'] += 1
                hdrtok = ' '.join(map(str, [1, *hdr['order'], *hdr['tau'], len(hdr['bits']), *hdr['bits'], status])) + '\n'
                path_n = os.path.join(outdir, f'B{i}_{n}.lean')
                write_bmodule(path_n, i, f'_{n}', modprefix, f'case {n} by toric charts (gauge {cur["perm"]})',
                              ['1 ' + ' '.join(map(str, cur['perm'])) + '\n', hdrtok] + ([f'@{tmp}'] if status == 1 else []) + ['0\n0\n'],
                              [i, 1, 1, int(status == 1), counts['charts'] if status == 1 else 0, counts['boxes'] if status == 1 else 0,
                               counts['entries'] if status == 1 else 0])
                stats['modules'].append(path_n)
                return True
            o.w([1, *hdr['order'], *hdr['tau'], len(hdr['bits']), *hdr['bits'], status], nl=True)
            stats['cases'] += 1
            if status == 1:
                with open(tmp) as tf:
                    while True:
                        chunk = tf.read(1 << 22)
                        if not chunk: break
                        o.f.write(chunk)
                stats['cases_ok'] += 1
                for kk in counts: stats[kk] += counts[kk]
            else: stats['cases_other'] += 1
            return True
        def part_cases():
            for _ in st.arr(): case()
            o.w([0], nl=True)
        top = {}
        for key in st.obj():
            if key == 'parts':
                for _ in st.arr():
                    o.w([1]); perm = None
                    for pk in st.obj():
                        if pk == 'perm':
                            perm = st.value(); o.w(perm if perm else list(range(6)), nl=True); cur['perm'] = perm if perm else list(range(6))
                        elif pk == 'cases':
                            if perm is None: raise ValueError('perm after cases')
                            part_cases()
                        else: st.value()
                    stats['parts'] += 1
                o.w([0], nl=True)
            elif key == 'cases':
                assert 'perm' in top, 'perm after cases'
                cur['perm'] = top['perm'] if top['perm'] else list(range(6))
                o.w([1]); o.w(cur['perm'], nl=True); part_cases(); o.w([0], nl=True); stats['parts'] += 1
            elif key == 'nums': NUMS[:] = st.value()
            else: top[key] = st.value()
            if maxbytes and not split and os.path.getsize(body) > maxbytes: raise ValueError('above the size limit')
    if os.path.exists(tmp): os.remove(tmp)
    if split:
        os.remove(body)
        if top.get('class') != 'prod' or top.get('id') != i: raise ValueError('id / class mismatch')
        return stats, (stats['modules'][0] if stats['modules'] else None)
    if top.get('class') != 'prod' or top.get('id') != i: raise ValueError('id / class mismatch')
    if stats['cases_ok'] == 0:
        os.remove(body); return stats, None
    path = os.path.join(outdir, f'B{i}.lean')
    write_bmodule(path, i, '', modprefix, 'cases by toric charts', [f'@{body}'],
                  [i, stats['parts'], stats['cases'], stats['cases_ok'], stats['charts'], stats['boxes'], stats['entries']])
    os.remove(body)
    return stats, path


# ---- cases by charts whose boxes carry tree certificates ({'tree': node}, prodverify.tree_refute / flip_refute): module S<id>.lean, checked by
#   ProdCert.checkSStr (lean/ProdCheck/Split.lean, soundness lean/CircleCount/ProdCert/SoundSplit.lean)
#   scert := 20261222 id parts;  part := perm[6] cases;  case := order[5] tau[6] nbits bits[nbits] status [charts if status = 1]
#   status 1: some box of the case has a tree and every certificate is supported (checked by S<id>.lean);  0: every box has a plain identity
#   (the case is checked by B<id>.lean);  2: some certificate of another kind (slack / frame / lift, sectors, corner split, hsplit, pchart,
#   divisor or cubic terms: not checked in Lean)
#   chart := par[4] boxes;  box := a[3] b[3] d[3] cert   (x_j = (a_j + b_j y_j) / d_j as for B)
#   cert  := 1 entries terms                  a plain identity (entries and terms as for B)
#          | 2 node                           a tree on the region of the box
#   node  := 1 a b node node                  {'split': [a, b], 'children': [n0, n1]}
#          | 2 a num den node node            {'cut': [a, num/den], 'children': [n0, n1]}
#          | 3 (1 a[3] b[3] d[3] entries terms)* 0      {'boxes': [...]}: boxes with plain identities
#          | 4 b node                         {'flip': b, 'children': [n0]}
# One-tree test format (export_tree_record, a record of the box prover with a tree): 20261223 order[5] par[4] box  (ProdCert.checkSTreeStr).
STAG = 20261222
TTAG = 20261223


def s_plain(st, g, cnt):
    """the entries and terms of a plain identity (the array at the stream position); False when a term is not supported (consumed)"""
    terms = {}; ne = 0; ok = True
    for _ in st.arr():
        term, beta, k, c = st.value()
        if not ok: continue
        key_ = json.dumps(term)
        if key_ not in terms:
            if not (type(term) is list and term and term[0] in KIND): ok = False; continue
            terms[key_] = (len(terms), term_tokens(term))
        c = coef(c); num, den = (c.split('/') + ['1'])[:2]
        g.w([1, terms[key_][0], *beta, *k, int(num), int(den)], nl=True); ne += 1
    if not ok: return False
    g.w([0], nl=True)
    for _, (k_, toks) in sorted(terms.items(), key=lambda kv: kv[1][0]): g.w([1, *toks], nl=True)
    g.w([0], nl=True)
    cnt['leaves'] += 1; cnt['entries'] += ne; cnt['terms'] += len(terms)
    return True


def s_region(lo, hi):
    """a, b, d of the box lo <= x <= hi: x_j = (a_j + b_j y_j) / d_j"""
    den = [lcm(l.denominator, h.denominator) for l, h in zip(lo, hi)]
    return [int(l * d) for l, d in zip(lo, den)], [int((h - l) * d) for l, h, d in zip(lo, hi, den)], den


def s_node(st, cnt, depth=0):
    """the tokens of a tree node (a string; the children are buffered), or None when it is not supported (the node is consumed)"""
    if depth > 64: raise ValueError('tree too deep')
    kind = head = body = None; ch = []; ok = True
    for key in st.obj():
        if not ok: st.skip(); continue
        if key in ('split', 'cut', 'flip') and kind is None: kind = key; head = st.value()
        elif key == 'children':
            for _ in st.arr():
                if not ok: st.skip(); continue
                c = s_node(st, cnt, depth + 1)
                if c is None: ok = False
                else: ch.append(c)
        elif key == 'boxes' and kind is None:
            kind = 'boxes'; buf = io.StringIO(); g = Out(buf)
            for _ in st.arr():
                lo = hi = None; done = False
                for bk in st.obj():
                    if not ok: st.skip(); continue
                    if bk == 'lo': lo = [Fraction(x) for x in st.value()]
                    elif bk == 'hi': hi = [Fraction(x) for x in st.value()]
                    elif bk == 'cert':
                        if st.peek() != '[' or lo is None or hi is None: st.skip(); ok = False; continue      # slack certificates: not supported
                        a, b, d = s_region(lo, hi); g.w([1, *a, *b, *d], nl=True); done = True
                        if not s_plain(st, g, cnt): ok = False
                    else: st.skip()
                if ok and not done: raise ValueError('box without certificate')
            g.w([0], nl=True); body = buf.getvalue()
        else: st.skip(); ok = False                                             # hsplit, pchart, unknown keys
    if not ok: return None
    cnt['nodes'] += 1
    if kind == 'boxes': return '3 ' + body
    if kind == 'split':
        a, b = [int(v) for v in head]
        if len(ch) != 2: raise ValueError('split without two children')
        return f'1 {a} {b}\n' + ch[0] + ch[1]
    if kind == 'cut':
        a = int(head[0]); c = Fraction(head[1])
        if len(ch) != 2: raise ValueError('cut without two children')
        return f'2 {a} {c.numerator} {c.denominator}\n' + ch[0] + ch[1]
    if kind == 'flip':
        if len(ch) != 1: raise ValueError('flip without one child')
        return f'4 {int(head)}\n' + ch[0]
    raise ValueError('bad tree node')


def s_chartbox(st, g, cnt):
    """a box of a chart (the object at the stream position): tokens a b d cert; False when its certificate is not supported (consumed)"""
    lo = hi = None; ok = True; done = False
    for bk in st.obj():
        if not ok: st.skip(); continue
        if bk == 'lo': lo = [Fraction(x) for x in st.value()]
        elif bk == 'hi': hi = [Fraction(x) for x in st.value()]
        elif bk == 'cert':
            if lo is None or hi is None: st.skip(); ok = False; continue
            a, b, d = s_region(lo, hi); done = True
            if st.peek() == '[':
                g.w([1, *a, *b, *d, 1], nl=True)
                if not s_plain(st, g, cnt): ok = False
            elif st.peek() == '{':
                node = None
                for ck in st.obj():
                    if ck == 'tree' and node is None and ok:
                        node = s_node(st, cnt)
                        if node is None: ok = False
                    else: st.skip(); ok = False                                  # psd / frame / lift / sectors / corner split
                if ok and node is not None: g.w([1, *a, *b, *d, 2]); g.f.write(node); cnt['treeboxes'] += 1
                else: ok = False
            else: st.skip(); ok = False
        else: st.skip()
    if ok and not done: raise ValueError('box without certificate')
    cnt['sboxes'] += 1
    return ok


def write_smodule(path, i, sfx, modprefix, comment, chunks, summary):
    """a module S<id><sfx>.lean: the string sdata<id><sfx> (the strings and files of chunks) and its two theorems"""
    with open(path, 'w') as f:
        f.write(f'import ProdCheck.Split\n\n/-! Certificate {i} (proofs/prod/{i}.json.gz), {comment}, exported by lean/tools/export_cert_lean.py. -/\n\n'
                f'namespace {modprefix}\n\n/-- {comment} of certificate {i} as integer tokens (grammar: lean/tools/export_cert_lean.py) -/\n'
                f'def sdata{i}{sfx} : String := "{STAG} {i} ')
        for c in chunks:
            if c.startswith('@'):
                with open(c[1:]) as b:
                    while True:
                        chunk = b.read(1 << 22)
                        if not chunk: break
                        f.write(chunk)
            else: f.write(c)
        f.write('"\n\n')
        f.write(f'/-- the summary (id, parts, cases by charts, cases checked here, charts, chart boxes, chart boxes with a tree, tree nodes, boxes with an\n'
                f'identity, entries) read back by the Lean parser -/\n'
                f'theorem ssummary{i}{sfx} : ProdCert.ssummaryStr sdata{i}{sfx} = {summary} := by\n  native_decide\n\n'
                f'/-- the identities of all boxes, the trees, the charts of every case -/\n'
                f'theorem scheck{i}{sfx} : ProdCert.checkSStr sdata{i}{sfx} = true := by\n  native_decide\n\nend {modprefix}\n')


def export_trees(i, outdir, modprefix, maxbytes=None, split=False):
    """the cases by charts of certificate i with tree certificates -> S<id>.lean (split: one module S<id>_<n>.lean per case checked here,
    n = number of the case among the cases by charts of the file, with the part structure of a one-case file)"""
    NUMS[:] = []; st = Stream(open_cert(i)); keys = ('charts', 'sboxes', 'treeboxes', 'nodes', 'leaves', 'entries', 'terms')
    stats = {'parts': 0, 'cases': 0, 'cases_ok': 0, 'cases_plain': 0, 'cases_other': 0, 'modules': [], **{k: 0 for k in keys}}
    body = os.path.join(outdir, f'.S{i}.body'); tmp = os.path.join(outdir, f'.S{i}.case'); cur = {'perm': None}
    with open(body, 'w') as f:
        o = Out(f)
        def case():
            hdr = {}; status = 0; cnt = {k: 0 for k in keys}; ok = True
            for key in st.obj():
                if key == 'trees':
                    status = 1
                    with open(tmp, 'w') as tf:
                        g = Out(tf)
                        for _ in st.arr():
                            for tk in st.obj():
                                if tk == 'par': g.w([1, *st.value()], nl=True)
                                elif tk == 'boxes':
                                    for _ in st.arr():
                                        if not ok: st.skip(); continue
                                        if not s_chartbox(st, g, cnt): ok = False
                                        if maxbytes and tf.tell() + (0 if split else o.f.tell()) > maxbytes: raise ValueError('above the size limit')
                                    g.w([0], nl=True)
                                else: st.skip()
                            cnt['charts'] += 1
                        g.w([0], nl=True)
                elif key == 'cones': st.skip(); status = -1
                else: hdr[key] = st.value()
            if status <= 0: return False
            status = 2 if not ok else (1 if cnt['treeboxes'] else 0)
            n = stats['cases']; stats['cases'] += 1
            stats['cases_ok' if status == 1 else ('cases_plain' if status == 0 else 'cases_other')] += 1
            if status == 1:
                for kk in keys: stats[kk] += cnt[kk]
            if split:
                if status == 1:
                    hdrtok = ' '.join(map(str, [1, *hdr['order'], *hdr['tau'], len(hdr['bits']), *hdr['bits'], 1])) + '\n'
                    path_n = os.path.join(outdir, f'S{i}_{n}.lean')
                    write_smodule(path_n, i, f'_{n}', modprefix, f'case {n} by toric charts with trees (gauge {cur["perm"]})',
                                  ['1 ' + ' '.join(map(str, cur['perm'])) + '\n', hdrtok, f'@{tmp}', '0\n0\n'],
                                  [i, 1, 1, 1] + [cnt[k] for k in ('charts', 'sboxes', 'treeboxes', 'nodes', 'leaves', 'entries')])
                    stats['modules'].append(path_n)
                return True
            o.w([1, *hdr['order'], *hdr['tau'], len(hdr['bits']), *hdr['bits'], status], nl=True)
            if status == 1:
                with open(tmp) as tf:
                    while True:
                        chunk = tf.read(1 << 22)
                        if not chunk: break
                        o.f.write(chunk)
            return True
        def part_cases():
            for _ in st.arr(): case()
            o.w([0], nl=True)
        top = {}
        for key in st.obj():
            if key == 'parts':
                for _ in st.arr():
                    o.w([1]); perm = None
                    for pk in st.obj():
                        if pk == 'perm':
                            perm = st.value(); o.w(perm if perm else list(range(6)), nl=True); cur['perm'] = perm if perm else list(range(6))
                        elif pk == 'cases':
                            if perm is None: raise ValueError('perm after cases')
                            part_cases()
                        else: st.value()
                    stats['parts'] += 1
                o.w([0], nl=True)
            elif key == 'cases':
                assert 'perm' in top, 'perm after cases'
                cur['perm'] = top['perm'] if top['perm'] else list(range(6))
                o.w([1]); o.w(cur['perm'], nl=True); part_cases(); o.w([0], nl=True); stats['parts'] += 1
            elif key == 'nums': NUMS[:] = st.value()
            else: top[key] = st.value()
            if maxbytes and not split and os.path.getsize(body) > maxbytes: raise ValueError('above the size limit')
    if os.path.exists(tmp): os.remove(tmp)
    if top.get('class') != 'prod' or top.get('id') != i: raise ValueError('id / class mismatch')
    if split:
        os.remove(body)
        return stats, (stats['modules'][0] if stats['modules'] else None)
    if stats['cases_ok'] == 0:
        os.remove(body); return stats, None
    path = os.path.join(outdir, f'S{i}.lean')
    write_smodule(path, i, '', modprefix, 'cases by toric charts with tree certificates', [f'@{body}'],
                  [i, stats['parts'], stats['cases'], stats['cases_ok']] + [stats[k] for k in ('charts', 'sboxes', 'treeboxes', 'nodes', 'leaves', 'entries')])
    os.remove(body)
    return stats, path


def export_tree_record(order, par, rec, path, name):
    """one chart box with its tree certificate (a JSON record of the box prover: lo, hi, cert {'tree': ...}) -> a test module with the
    string tdata<name> (format 20261223 order[5] par[4] box) and the theorem tcheck<name> : ProdCert.checkSTreeStr tdata<name> = true"""
    cnt = {k: 0 for k in ('charts', 'sboxes', 'treeboxes', 'nodes', 'leaves', 'entries', 'terms')}
    st = Stream(io.StringIO(json.dumps({'lo': rec['lo'], 'hi': rec['hi'], 'cert': rec['cert']}))); buf = io.StringIO(); g = Out(buf)
    if not s_chartbox(st, g, cnt): raise ValueError('certificate not supported')
    with open(path, 'w') as f:
        f.write(f'import ProdCheck.Split\n\n/-! One chart box with its tree certificate, exported by lean/tools/export_cert_lean.py. -/\n\nnamespace ProdCert.Data\n\n'
                f'def tdata{name} : String := "{TTAG} {" ".join(map(str, order))} {" ".join(map(str, par))} ')
        f.write(buf.getvalue()[2:])                                               # without the list tag '1 ' of the box
        f.write(f'"\n\ntheorem tcheck{name} : ProdCert.checkSTreeStr tdata{name} = true := by\n  native_decide\n\nend ProdCert.Data\n')
    return cnt


def write_index(outdir):
    """CircleCount/ProdCert/Data/All.lean: imports the data modules, one soundness corollary per module
    (C<id>: cases by cones, ProdCert.checkStr_sound;  B<id>: cases by toric charts, ProdCert.checkBStr_sound)"""
    mods = sorted(f[:-5] for f in os.listdir(outdir) if f[0] in 'CBS' and f.endswith('.lean') and f[1:-5].replace('_', '').isdigit())
    key = lambda m: tuple(int(x) for x in m[1:].split('_'))
    cids = sorted(m[1:] for m in mods if m[0] == 'C'); bids = sorted((m[1:] for m in mods if m[0] == 'B'), key=lambda x: tuple(map(int, x.split('_'))))
    sids = sorted((m[1:] for m in mods if m[0] == 'S'), key=lambda x: tuple(map(int, x.split('_'))))
    with open(os.path.join(outdir, 'All.lean'), 'w') as f:
        f.write('import CircleCount.ProdCert.Sound\nimport CircleCount.ProdCert.SoundBox\n')
        if sids: f.write('import CircleCount.ProdCert.SoundSplit\n')
        for m in sorted(mods, key=lambda m: (m[0], key(m))): f.write(f'import CircleCount.ProdCert.Data.{m}\n')
        f.write('\n/-! The product-relaxation certificates checked in Lean (generated by lean/tools/export_cert_lean.py --index).\n'
                'C<id>: the string `data<id>` parses to a certificate all of whose cases certified by cones are refuted\n'
                '(`ProdCert.CertRefuted`).  B<id>: the string `bdata<id>` parses to box data all of whose cases by toric charts\n'
                'with plain box identities are refuted (`ProdCert.BCertRefuted`).' + (
                '  S<id>: the string `sdata<id>` parses to tree data all of whose cases\n'
                'with tree certificates are refuted (`ProdCert.SCertRefuted`).' if sids else '') + '  See lean/CERTS.md. -/\n\n'
                'namespace ProdCert.Data\n\n')
        cids = sorted(cids, key=int)
        f.write(f'/-- the ids of the certificates whose cases by cones are checked here -/\ndef checkedConeIds : List Nat := [{", ".join(cids)}]\n\n')
        f.write(f'/-- the box modules (certificate id, or id_case for a file split by cases) -/\ndef checkedChartModules : List String := '
                f'[{", ".join(chr(34) + b + chr(34) for b in bids)}]\n\n')
        if sids: f.write(f'/-- the tree modules (certificate id, or id_case for a file split by cases) -/\ndef checkedTreeModules : List String := '
                         f'[{", ".join(chr(34) + s + chr(34) for s in sids)}]\n\n')
        for i in cids:
            f.write(f'theorem refuted{i} : ∃ c, ProdCert.parse data{i} = some c ∧ ProdCert.CertRefuted c :=\n'
                    f'  ProdCert.checkStr_sound _ check{i}\n\n')
        for i in bids:
            f.write(f'theorem brefuted{i} : ∃ c, ProdCert.bparse bdata{i} = some c ∧ ProdCert.BCertRefuted c :=\n'
                    f'  ProdCert.checkBStr_sound _ bcheck{i}\n\n')
        for i in sids:
            f.write(f'theorem srefuted{i} : ∃ c, ProdCert.sparse sdata{i} = some c ∧ ProdCert.SCertRefuted c :=\n'
                    f'  ProdCert.checkSStr_sound _ scheck{i}\n\n')
        f.write('end ProdCert.Data\n')
    return mods

if __name__ == '__main__':
    if sys.argv[1] == '--index': print(len(write_index(sys.argv[2])), 'certificates indexed'); sys.exit(0)
    if sys.argv[1] in ('--trees', '--trees-split'):   # python3 export_cert_lean.py --trees OUTDIR MAXMB ID [ID ..]
        outdir = sys.argv[2]; maxb = int(float(sys.argv[3]) * 1e6); os.makedirs(outdir, exist_ok=True)
        for i in [int(x) for x in sys.argv[4:]]:
            t0 = time.time()
            try:
                stats, path = export_trees(i, outdir, 'ProdCert.Data', maxb, split=sys.argv[1] == '--trees-split')
                stats['modules'] = len(stats['modules'])
                print(i, 'trees' if path else 'no-trees', json.dumps(stats, sort_keys=True), os.path.getsize(path) if path else 0, f'{time.time() - t0:.1f}s', flush=True)
            except Exception as e:
                print(i, 'skipped', type(e).__name__, str(e)[:200], flush=True)
                for p in glob.glob(os.path.join(outdir, f'.S{i}.*')) + glob.glob(os.path.join(outdir, f'S{i}_*.lean')): os.remove(p)
        sys.exit(0)
    if sys.argv[1] in ('--boxes', '--boxes-split'):   # python3 export_cert_lean.py --boxes OUTDIR MAXMB ID [ID ..]
        outdir = sys.argv[2]; maxb = int(float(sys.argv[3]) * 1e6); os.makedirs(outdir, exist_ok=True)
        for i in [int(x) for x in sys.argv[4:]]:
            t0 = time.time()
            try:
                stats, path = export_boxes(i, outdir, 'ProdCert.Data', maxb, split=sys.argv[1] == '--boxes-split')
                stats['modules'] = len(stats['modules'])
                print(i, 'boxes' if path else 'no-boxes', json.dumps(stats, sort_keys=True), os.path.getsize(path) if path else 0, f'{time.time() - t0:.1f}s', flush=True)
            except Exception as e:
                print(i, 'skipped', type(e).__name__, str(e)[:200], flush=True)
                for p in glob.glob(os.path.join(outdir, f'.B{i}.*')) + glob.glob(os.path.join(outdir, f'B{i}_*.lean')): os.remove(p)
        sys.exit(0)
    outdir = sys.argv[1]; ids = [int(x) for x in sys.argv[2:]]; os.makedirs(outdir, exist_ok=True)
    for i in ids:
        t0 = time.time()
        try:
            stats, path = export(i, outdir, 'ProdCert.Data')
            status = 'ok' if stats['cases_trees'] == 0 else ('partial' if stats['cases_cones'] else 'charts-only')
            print(i, status, json.dumps(stats, sort_keys=True), os.path.getsize(path) if path else 0, f'{time.time() - t0:.1f}s', flush=True)
        except Exception as e:
            print(i, 'skipped', type(e).__name__, str(e)[:200], flush=True)
            for p in glob.glob(os.path.join(outdir, f'.C{i}.body')): os.remove(p)
