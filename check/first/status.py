"""Current status of n=6: realized / proven non-circularizable / undecided, and bounds."""
import subprocess, sys
A = 609423
import glob, os
# realised = exactly verified witnesses only (falls back to raw witness files if not yet verified)
real = set(int(l) for l in open('data/verified_6.txt') if l.strip()) if os.path.exists('data/verified_6.txt') else set()
nc = {}
for fn, why in [('data/inherit_6.txt', 'inherit'), ('data/external_nonreal_6.txt', 'published'), ('data/flow_nonreal_6.txt', 'flow'), ('data/angle_nonreal_6.txt', 'angle'), ('data/lorentz_nonreal_6.txt', 'lorentz'), ('data/aux_nonreal_6.txt', 'aux'), ('data/hyp_nonreal_6.txt', 'hyp')]:
    try:
        for l in open(fn):
            if l.strip(): nc.setdefault(int(l.split()[1]), l.split()[2] if why == 'aux' and len(l.split()) > 2 else why)
    except FileNotFoundError: pass
assert not (real & set(nc)), "conflict!"
und = [i for i in range(A) if i not in real and i not in nc]
from collections import Counter
print('realized', len(real), ' non-circ', len(nc), dict(Counter(nc.values())), ' undecided', len(und))
base = ''.join(f'6 {i}\n' for i in nc) + open('data/nonreal_5.txt').read()
open('data/excl_upper.txt', 'w').write(base)
open('data/excl_lower.txt', 'w').write(base + ''.join(f'6 {i}\n' for i in und))
open('data/undecided_6.txt', 'w').write(''.join(f'{i}\n' for i in und))
for name in ['lower', 'upper']:
    out = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'count.py'), '6', f'data/excl_{name}.txt'], capture_output=True, text=True).stdout.strip().splitlines()[-1]
    print(name.upper(), 'BOUND:', out)
