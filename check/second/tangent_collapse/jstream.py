"""jstream: lazy reading of a large JSON document held as one str.
walk(text, lazy, cb) parses the containers with a small recursive descent; every value whose path satisfies lazy(path) is decoded
on its own by json's raw_decode (C speed), handed to cb(path, value) and not kept (replaced by None).  Written for this review."""
import json
_dec = json.JSONDecoder()
WS = ' \t\n\r'


def _ws(t, i):
    while t[i] in WS: i += 1
    return i


def walk(t, lazy, cb, i=0, path=()):
    """returns (value, end position)"""
    i = _ws(t, i)
    if lazy(path):
        v, e = _dec.raw_decode(t, i); cb(path, v); del v; return None, e
    c = t[i]
    if c == '{':
        out = {}; i = _ws(t, i + 1)
        if t[i] == '}': return out, i + 1
        while True:
            k, i = _dec.raw_decode(t, _ws(t, i)); i = _ws(t, i); assert t[i] == ':'
            v, i = walk(t, lazy, cb, i + 1, path + (k,)); out[k] = v; i = _ws(t, i)
            if t[i] == ',': i += 1; continue
            assert t[i] == '}'; return out, i + 1
    if c == '[':
        out = []; i = _ws(t, i + 1)
        if t[i] == ']': return out, i + 1
        n = 0
        while True:
            v, i = walk(t, lazy, cb, i, path + (n,)); out.append(v); n += 1; i = _ws(t, i)
            if t[i] == ',': i += 1; continue
            assert t[i] == ']'; return out, i + 1
    return _dec.raw_decode(t, i)


def load_gz(fn):
    import gzip, glob, os
    pieces = sorted(glob.glob(fn + '.part[0-9][0-9]'))
    if os.path.exists(fn) or not pieces:
        with gzip.open(fn, 'rb') as f: return f.read().decode('ascii')
    return gzip.decompress(b''.join(open(p, 'rb').read() for p in pieces)).decode('ascii')
