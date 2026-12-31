"""cmp_cases.py: the rows of a case of the first programs (pcert) in the notation of ../myframe.py, for the comparison in test_draw.py"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, os, json, itertools, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import myarr, myframe
sys.path.insert(1, SIX + '/check/first'); os.chdir(SIX + '/check/work'); import qlp, pcert, chi, hyp_lp

CODES = myarr.load_codes(SIX + '/check/work/data/arr_6.txt')

def repo_rows(rows):
    """the linear rows of a repository case in my notation (s, a, b), a <= b, the inside points with future signs, the arcs"""
    lin = set(); ins = {}; arcs = set()
    have = {(sg, va, vb) for sg, va, vb in rows if va == vb and len(va) == 2}
    for sg, va, vb in rows:
        if len(va) == 1 and len(vb) == 1 and va[0][0] == -1 and vb[0][0] == -1:
            a, b = sorted((tuple(va[0][1]), tuple(vb[0][1]))); s = sg * va[0][2] * vb[0][2]; lin.add((s, a, b))
            if a == b and s == -1: ins[a] = None
        if sg == -1 and len(va) + len(vb) == 3:
            one, two = (va, vb) if len(va) == 1 else (vb, va)
            if len(one) == 1 and len(two) == 2 and one[0][0] == -1 and two[0][0] == -1 and type(two[1][0]) is int and two[1][0] >= 0 and (-1, two, two) in have:
                arcs.add((tuple(one[0][1]), one[0][2], frozenset({(tuple(two[0][1]), two[0][2]), (tuple(two[1][1]), two[1][2])})))
        if sg == -1 and len(va) == 1 and va == vb and va[0][0] == -1: ins[tuple(va[0][1])] = va[0][2]
    return frozenset(lin), ins, frozenset(arcs)

def my_arcs(alt):
    return frozenset((X, c, frozenset({(P, cP), (R, cR)})) for X, c in alt['inside'].items() for P, cP, R, cR in alt['arcs'])
