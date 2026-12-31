"""mycert: access to a certificate split by jsplit (skeleton + seekable entry file)"""
import json, os, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; CERTS = os.environ.get('MC_CERTDIR') or SIX + '/proofs/prod'

class Split:
    def __init__(self, prefix):
        self.prefix = prefix
        with open(prefix + '.skel.json') as f: self.skel = json.load(f)
        self.fe = open(prefix + '.ent', 'rb')
        self.nums = None
        if isinstance(self.skel.get('nums'), dict): self.nums = self.read(self.skel['nums']['$N'][:2])
    OVERLAY = None                                              # test mode (env MC_OVERLAY = json file {byte offset: replacement line})
    def read(self, ref):
        if Split.OVERLAY is None:
            p = os.environ.get('MC_OVERLAY'); Split.OVERLAY = {int(k): v for k, v in json.load(open(p)).items()} if p else {}
        off, cnt = ref[0], ref[1]; self.fe.seek(off); out = []
        for _ in range(cnt):
            pos = self.fe.tell(); ln = self.fe.readline()
            out.append(json.loads(Split.OVERLAY[pos] if pos in Split.OVERLAY else ln))
        return out
    def entries(self, val):
        """val: the skeleton value of a 'cert' / 'psd' array"""
        assert isinstance(val, dict) and '$E' in val
        return self.read(val['$E'])
    def close(self): self.fe.close()

def split(i, prefix, mode='full'):
    fn = os.path.join(CERTS, f'{i}.json.gz')
    r = subprocess.run([SIX + '/check/work/bin/jsplit', mode, fn, prefix], capture_output=True, text=True)
    if r.returncode: raise RuntimeError(r.stderr)
    return Split(prefix)

def rebuild(sp, v):
    """the full document (for small files: test of the splitter)"""
    if isinstance(v, dict):
        if '$E' in v and len(v) == 1: return sp.read(v['$E'])
        if '$N' in v and len(v) == 1: return sp.read(v['$N'])
        return {k: rebuild(sp, x) for k, x in v.items()}
    if isinstance(v, list): return [rebuild(sp, x) for x in v]
    return v
