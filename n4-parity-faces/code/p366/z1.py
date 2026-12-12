"""P366 step 1b: which couplings of the parity LP are needed.
LP over facet variables where a shared facet (Lemma G: X, Y, singleton) is either one variable (coupled) or split into one
copy per face (decoupled).  Coupling kinds: 'S' singleton (window-window), 'BW' X/Y between a block and a window,
'BB' X/Y between two blocks.  mode = set of kept kinds.  value(mode) decreases as more kinds are kept; all kinds = parity LP.
usage: python3 z1.py Z0.json OUT.json   (runs every state with Z0 > k^2, plus a control sample)"""
import sys, os, json, itertools
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R

def is_window(f):
    return f[1] - f[0] == 3

def faces_cycles(g):
    k = (len(g) - 2) // 2
    out = {}
    for f in R.parity_faces(k):
        T = R.T_of(*f); c = R.cycle_from_path(g, T)
        out[f] = [R.Qmask_of_edge(T, e) for e in c]
    return out

def value(g, keep):
    N = len(g); k = (N - 2) // 2
    cyc = faces_cycles(g)
    owners = {}
    for f, c in cyc.items():
        for Q in c:
            owners.setdefault(Q, []).append(f)
    def kind(Q):
        fs = owners[Q]
        if len(fs) == 1:
            return None
        assert len(fs) == 2, fs
        nw = sum(is_window(f) for f in fs)
        return {2: 'S', 1: 'BW', 0: 'BB'}[nw]
    cp = R.crossing_pairs(g)
    Sm = {R.S(*p): p for p in cp}
    obj = {}; cycles = []
    for f, c in cyc.items():
        keys = []
        for Q in c:
            kd = kind(Q)
            key = Q if (kd is None or kd in keep) else (Q, f)
            keys.append(key)
            if Q in Sm:
                # objective: H-facet counted once; if split (only singletons can be shared H-facets), give it to the lower window
                if key == Q or f == min(owners[Q]):
                    obj[key] = R.iota(g, *Sm[Q])
        cycles.append(keys)
    # crossing pairs on no cycle cannot occur (every crossing H-facet lies on its parity face's cycle)
    keymap = {}
    def norm(x):
        return keymap.setdefault(x, len(keymap))
    obj2 = {norm(x): w for x, w in obj.items()}
    cyc2 = [[norm(x) for x in c] for c in cycles]
    return R.lp_value(obj2, cyc2)

if __name__ == '__main__':
    res = json.load(open(sys.argv[1]))
    sel = [r for r in res if r['Z0'] > r['k'] ** 2 + 1e-9]
    ctrl = [r for r in res if r['Z0'] <= r['k'] ** 2 + 1e-9][::40]
    modes = {'none': set(), 'S': {'S'}, 'S+BW': {'S', 'BW'}, 'S+BB': {'S', 'BB'}, 'all': {'S', 'BW', 'BB'}}
    out = []
    for tag, group in (('fail', sel), ('ctrl', ctrl)):
        for r in group:
            g = [tuple(Fr(x) for x in v) for v in r['g']]
            vals = {m: round(value(g, kp), 6) for m, kp in modes.items()}
            out.append(dict(tag=tag, V=r['V'], k=r['k'], U=r['U'], Z0=r['Z0'], par=r['par'], vals=vals, g=r['g']))
    json.dump(out, open(sys.argv[2], 'w'))
    import collections
    for tag in ('fail', 'ctrl'):
        for V in (11, 13, 15, 17):
            rows = [o for o in out if o['tag'] == tag and o['V'] == V]
            if not rows:
                continue
            K = rows[0]['k'] ** 2
            print(tag, 'V=%d n=%d' % (V, len(rows)), {m: sum(o['vals'][m] <= K + 1e-9 for o in rows) for m in modes},
                  'check S=Z0:', sum(abs(o['vals']['S'] - o['Z0']) < 1e-6 for o in rows),
                  'all=par:', sum(abs(o['vals']['all'] - o['par']) < 1e-6 for o in rows))
