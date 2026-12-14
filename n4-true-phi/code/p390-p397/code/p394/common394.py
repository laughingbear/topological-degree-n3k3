"""P394 common: load states (census, kills, P391b/P392 boundary states, batch-13 referee states), exact signs for coordinates."""
import sys, os, json, glob
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..')
for p in ('p378', 'p385', 'p392'): sys.path.insert(0, os.path.join(ROOT, p))
import walk378 as W, face385 as F, walk392 as WK
I = W.I
D = os.path.join(ROOT, 'data')
_TIX = {}
def tix(N):
    if N not in _TIX: _TIX[N] = W.tix_of(N)
    return _TIX[N]
def coord_items(group, glist):
    out = []; seen = set()
    for name, g in glist:
        N = len(g); v = WK.exact_signs(g, tix(N))
        if v is None: continue
        b = (N, v.tobytes())
        if b in seen: continue
        seen.add(b); out.append(dict(group=group, name=name, N=N, vec=v, g=g))
    return out
def load(groups):
    items = []
    if 'census' in groups:
        for i, r in enumerate(json.load(open(os.path.join(D, 'census385_states.json')))['kept']):
            items.append(dict(group='census', name='census#%d' % i, N=r['N'], vec=np.array(r['chi'], dtype=np.int8), g=None))
    if 'kill' in groups:
        wk = json.load(open(os.path.join(D, 'p384', 'w384_abs_N14_s41.json'))); seen = set()
        for x in wk['kills']:
            v = tuple(x['vec'])
            if v in seen: continue
            seen.add(v); items.append(dict(group='kill', name='kill#%d' % len(seen), N=wk['N'], vec=np.array(v, dtype=np.int8), g=None))
    if 'bound' in groups:
        gl = []
        for f in sorted(glob.glob(os.path.join(D, 'p391', 'w391b_*.json'))):
            d = json.load(open(f))
            for j, x in enumerate(d.get('top', []) + d.get('kills', [])):
                if x.get('g'): gl.append(('%s:top%d' % (os.path.basename(f), j), x['g']))
        for f in sorted(glob.glob(os.path.join(D, 'p392', 'w392_*.json'))):
            d = json.load(open(f))
            for j, x in enumerate(d.get('best', [])):
                if x.get('g'): gl.append(('%s:best%d' % (os.path.basename(f), j), x['g']))
        items += coord_items('bound', gl)
    if 'ref' in groups:
        gl = []
        for f in sorted(glob.glob(os.path.join(D, 'ref', '*.json'))):
            d = json.load(open(f)); b = os.path.basename(f)
            if 'g' in d and isinstance(d['g'], list): gl.append((b, d['g']))
            for key in ('fails', 'cases'):
                for j, x in enumerate(d.get(key, [])):
                    if isinstance(x, dict) and x.get('g'): gl.append(('%s:%s%d' % (b, key, j), x['g']))
        items += coord_items('ref', gl)
    return items
def reverse_vec(vec, N, eps):
    """chi'(a,b,c) = -eps * chi(N-1-c, N-1-b, N-1-a) for a < b < c (g'_i = eps * g_{N-1-i})."""
    T = tix(N); out = np.empty_like(vec)
    for (a, b, c), i in T.items():
        out[i] = -eps * vec[T[(N - 1 - c, N - 1 - b, N - 1 - a)]]
    return out
