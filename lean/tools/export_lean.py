"""Export data for the Lean development:
   - aggregated Burnside term tables for n<=5 (pseudocircle version and circle version)
   - for n=6: per sphere arrangement the number of unoriented plane classes (face orbits)
     and the status (0 undecided, 1 realised by a verified witness, 2 proven non-circularizable)
   - term table for n=6 (pseudocircles) to reproduce 17,552,169"""
import os, sys, glob
from fractions import Fraction
from collections import defaultdict
SIX = os.path.abspath(__file__).rsplit('/lean/', 1)[0]; os.chdir(SIX + '/check/work/first/run')          # the lists that the complete check with the first programs has made
sys.argv = ['count.py', '6']
src = open(SIX + '/check/first/count.py').read().split('def mul(')[0]
exec(src)    # defines UN, OR (all arrangements, no exclusions) and terms_of
def lean_tables(UNt, ORt, nmax):
    def tl(T):
        out = []
        for n in range(1, nmax + 1):
            items = []
            for k, v in sorted(T[n].items(), key=lambda kv: str(kv[0])):
                if k[0] == 'R': t = f"Term.R [{', '.join(map(str, k[1]))}]"
                else: t = f"Term.M {k[1]} {k[2]}"
                items.append(f"({t}, ({v.numerator} : ℚ) / {v.denominator})")
            out.append(f"  ({n}, [{', '.join(items)}])")
        return "[\n" + ",\n".join(out) + "]"
    return tl(UNt), tl(ORt)
# circle tables for n<=5: exclude the 4 non-circularizable 5-arrangements
nc5 = set(int(l.split()[1]) for l in open('data/nonreal_5.txt'))
UNc = [defaultdict(Fraction) for _ in range(7)]; ORc = [defaultdict(Fraction) for _ in range(7)]
for n in range(1, 6):
    if n == 1:
        UNc[1] = UN[1]; ORc[1] = OR[1]; continue
    for idx, ln in enumerate(open(f'data/aut_{n}.txt')):
        if n == 5 and idx in nc5: continue
        x = list(map(int, ln.split())); F, A = x[0], x[1]
        groups = []; pos = 2
        for _ in range(A): groups.append((x[pos], x[pos + 1:pos + 1 + F])); pos += 1 + F
        u, o = terms_of(F, groups)
        for k, v in u.items(): UNc[n][k] += v
        for k, v in o.items(): ORc[n][k] += v
pu, po = lean_tables(UN, OR, 6)
cu, co = lean_tables(UNc, ORc, 5)
# per arrangement orbit counts and status for n=6
orb = []
for ln in open('data/aut_6.txt'):
    x = list(map(int, ln.split())); F, A = x[0], x[1]
    gs = [x[2 + k * (F + 1) + 1: 2 + (k + 1) * (F + 1)] for k in range(A)]
    orb.append(len({frozenset(g[f] for g in gs) for f in range(F)}))
real = set(int(l) for l in open('data/verified_6.txt') if l.strip())
nc = set()
for fn in ['data/inherit_6.txt'] + [f'data/{k}_nonreal_6.txt' for k in ('flow', 'angle', 'lorentz', 'hyp', 'qlp', 'prod', 'collapse', 'tangent', 'keyflow')]:     # the classes with certificates
    nc |= set(int(l.split()[1]) for l in open(fn) if l.strip())
assert not (real & nc)
st = ''.join('1' if i in real else '2' if i in nc else '0' for i in range(len(orb)))
assert max(orb) < 60
orbs = ''.join(chr(48 + o) for o in orb)
with open(sys.argv[1] if len(sys.argv) > 1 and sys.argv[1].endswith('.lean') else SIX + '/lean/CircleCount/Data.lean', 'w') as f:
    f.write("import CircleCount.Series\n\nnamespace CircleCount\n\n")
    f.write(f"/-- Burnside term tables, pseudocircles, n ≤ 6 (unoriented). -/\ndef pseudoUN : Tables := {pu}\n\n")
    f.write(f"/-- Burnside term tables, pseudocircles, n ≤ 6 (oriented). -/\ndef pseudoOR : Tables := {po}\n\n")
    f.write(f"/-- Burnside term tables, circles, n ≤ 5 (unoriented). -/\ndef circUN : Tables := {cu}\n\n")
    f.write(f"/-- Burnside term tables, circles, n ≤ 5 (oriented). -/\ndef circOR : Tables := {co}\n\n")
    f.write("/-- number of plane classes (face orbits) of each connected sphere 6-arrangement, char 48+k -/\n")
    f.write(f'def orbStr : String := "{orbs}"\n\n')
    f.write("/-- status: '1' realised (verified circle witness), '2' proven non-circularizable, '0' undecided -/\n")
    f.write(f'def statusStr : String := "{st}"\n\nend CircleCount\n')
print('exported', len(orb), 'arrangements; realised', st.count('1'), 'nonreal', st.count('2'), 'undecided', st.count('0'))
print('sum orb all =', sum(orb))
