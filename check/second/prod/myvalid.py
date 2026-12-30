"""myvalid: the validity rules for the terms of a case (Lemma 10.1 and Lemma 11.1, my derivation); no repository code."""
import json

def is_tri(t): return type(t) is list and len(t) == 3 and all(type(x) is int and 0 <= x < 6 for x in t) and t[0] < t[1] < t[2]
def is_row(r): return type(r) is list and len(r) == 3 and r[0] in (1, -1) and type(r[0]) is int and is_tri(r[1]) and is_tri(r[2])
def rowkey(r): a, b = sorted((tuple(r[1]), tuple(r[2]))); return (r[0], a, b)

def valid(term, V, ctx, stats, depth=0):
    """V = (lin, inside, cross, non, arcs); returns None or the reason"""
    lin, ins, cross, non, arcs = V
    if type(term) is not list or not term: return 'not a term'
    k = term[0]; stats[k] = stats.get(k, 0) + (depth == 0)
    if k == 'L':
        if len(term) != 3 or not is_row(term[1]) or not is_row(term[2]): return 'bad L'
        if rowkey(term[1]) not in lin or rowkey(term[2]) not in lin: return 'L: row not valid'
        return None
    if k in ('D', 'N'):
        if len(term) != 3 or not is_tri(term[1]) or not is_tri(term[2]) or term[1] == term[2]: return 'bad D/N'
        P, R = tuple(term[1]), tuple(term[2]); sh = tuple(sorted(set(P) & set(R)))
        if k == 'D': return None if ((len(sh) == 2 and sh in cross) or (P in ins and R in ins)) else 'D not valid'
        return None if (len(sh) == 2 and sh in non) else 'N not valid'
    if k == 'A':
        if len(term) != 5 or term[1] not in (1, 2) or type(term[1]) is not int: return 'bad A'
        try: (X, cX), (P, cP), (R, cR) = [(v[0], v[1]) for v in term[2:5]]
        except Exception: return 'bad A'
        if not (is_tri(X) and is_tri(P) and is_tri(R)) or any(c not in (1, -1) or type(c) is not int for c in (cX, cP, cR)): return 'bad A'
        if ins.get(tuple(X)) != cX: return 'A: X is not a future inside point with this sign'
        if frozenset({(tuple(P), cP), (tuple(R), cR)}) not in arcs: return 'A: P, R are not the signed end rays of a sector of a pair with K empty'
        return None
    if k == 'R':
        if len(term) != 3 or not is_tri(term[1]) or type(term[2]) is not list or len(term[2]) != 4 or any(type(z) is not int for z in term[2]) or not any(term[2]): return 'bad R'
        return None if tuple(term[1]) in ins else 'R: not an inside point'
    if k == 'S':
        if len(term) != 2 or type(term[1]) is not list or len(term[1]) != 10 or any(type(z) is not int for z in term[1]) or not any(term[1]): return 'bad S'
        return None
    if k == 'C':
        if depth or len(term) != 3 or not is_row(term[1]): return 'bad C'
        if rowkey(term[1]) not in lin: return 'C: row not valid'
        if type(term[2]) is not list or not term[2] or term[2][0] not in ('L', 'D', 'N', 'A', 'R', 'S'): return 'C: bad inner term'
        return valid(term[2], V, ctx, stats, 1)
    if k == 'H':
        if depth or len(term) != 5 or term[2] not in (1, -1) or type(term[3]) is not int or not 1 <= term[3]: return 'bad H'
        if (json.dumps(term[1]), term[2]) not in ctx: return 'H: no divisor split (h, sigma) on the path'
        if type(term[4]) is not list or not term[4] or term[4][0] not in ('L', 'D', 'N', 'A', 'R', 'S'): return 'H: bad inner term'
        return valid(term[4], V, ctx, stats, 1)
    return 'unknown kind ' + repr(k)

