"""Angle refutation of Lorentz sign cases.

For crossing circles C_i, C_j the Lorentz inner product is <c_i,c_j> = -cos(pi theta_ij), theta_ij the inside-both
crossing angle in units of pi (the variable th{i}{j} of angle_cert3.build).  So a branch sign v of <c_i,c_j> gives
    v = +1: theta_ij > 1/2,   v = -1: theta_ij < 1/2,   v = 0: theta_ij = 1/2,
added to the angle model as a fact 'G-sign C{i},C{j} {v:+d}' (strict sides via eps, like every other strict fact).
If the angle model with these facts has max eps <= 0, the sign case is impossible; the certificate is the usual
angle certificate (facts + exact B&B leaves) and is checked by check_cert.check on the augmented model.
"""
import os
from fractions import Fraction as Fr
import angle_cert3 as ac

def th_vars(M):
    return {nm: x for x, nm in enumerate(M.name) if nm.startswith('th')}

def add_sign_facts(M, gs):
    """gs: iterable of ((i, j), v); returns False if some pair has no theta variable"""
    th = th_vars(M)
    for (i, j), v in sorted(gs):
        t = th.get(f'th{i}{j}')
        if t is None: return False
        h = Fr(1, 2)
        if v > 0: rows = [({t: Fr(1), M.EPS: Fr(-1)}, h, None)]
        elif v < 0: rows = [({t: Fr(1), M.EPS: Fr(1)}, None, h)]
        else: rows = [({t: Fr(1)}, h, h)]
        M.fact(f'G-sign C{i},C{j} {v:+d}', rows)
    return True

def model(A, gs):
    M = ac.build(A)
    return M if add_sign_facts(M, gs) else None

def refute(A, gs, tl=60, base=None):
    """angle certificate (dict) refuting the sign case gs, or None"""
    M = model(A, gs)
    if M is None: return None
    allf = list(range(len(M.facts)))
    if not ac.winding_range_ok(M, allf): return None
    if not ac.milp_infeasible(M, allf, tl): return None
    nodes = ac.exact_bb(M, allf, maxnodes=20000)
    if nodes is None: return None
    return {'facts': [M.facts[f][0] for f in allf],
            'leaves': [{'lo': {M.name[x] + '#' + str(x): str(v) for x, v in lo.items()},
                        'hi': {M.name[x] + '#' + str(x): str(v) for x, v in hi.items()},
                        'kind': kind, 'lam': [str(l) for l in lam]} for lo, hi, kind, lam in ac.RECORD]}

def check(A, cert, gs):
    import check_cert
    M = model(A, gs)
    if M is None: return 'no theta variable for a branch pair'
    return check_cert.check(A, cert, M)
