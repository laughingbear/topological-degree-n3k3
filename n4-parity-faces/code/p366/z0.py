"""P366 step 1: zero-price split bound on stored near-tight states.
usage: python3 z0.py WALKDIR OUT.json [maxstates_per_V]
For each distinct stored state (p364 walk files, field 'tight'):
  parity LP (reflib8.family_lp_from_path), per-block local LP max v_f (objective iota on the crossing tile pairs, every other
  facet of the cycle free), window-chain LP Wd (all windows, objective iota on window-tile pairs + singletons),
  Z0 = sum v_f + Wd  (>= parity LP: shared X/Y facets decoupled).  Tile data: crossings, grid-free flag (referee item9b rule)."""
import sys, os, json, glob, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R

def tile_pairs(s, t):
    return [(2*s-1, 2*t), (2*s-1, 2*t+1), (2*s, 2*t), (2*s, 2*t+1)]

def analyse(g):
    N = len(g); k = (N - 2) // 2
    cp = R.crossing_pairs(g)
    io = {p: R.iota(g, *p) for p in cp}
    cyc = {}; cycedges = {}
    for (a, b) in R.parity_faces(k):
        T = R.T_of(a, b); c = R.cycle_from_path(g, T)
        pos = {x: p for p, x in enumerate(T)}
        cycedges[(a, b)] = [tuple(sorted((pos[e[0]], pos[e[1]]))) for e in c]
        cyc[(a, b)] = [R.Qmask_of_edge(T, e) for e in c]
    blocks = []
    for (a, b) in R.parity_faces(k):
        if b - a == 3:
            continue
        s, t = (a + 1) // 2, b // 2
        cr = [p for p in tile_pairs(s, t) if p in cp]
        obj = {R.S(*p): io[p] for p in cr}
        v = R.lp_value(obj, [cyc[(a, b)]]) if cyc[(a, b)] else 0.0
        ce = cycedges[(a, b)]
        exists = {(0, 1): True, (1, 2): s >= 2, (3, 4): t <= k - 1, (4, 5): True}
        wt = [e for e in ce if e in exists]
        gfree = len(cr) == 3 and not [e for e in wt if exists[e]]
        blocks.append(dict(s=s, t=t, c=len(cr), v=round(v, 6), within=[list(e) for e in wt], gfree=gfree))
    # window chain
    obj = {}; wcyc = []; diag = []
    for s in range(1, k):
        cr = [p for p in tile_pairs(s, s + 1) if p in cp]
        diag.append(dict(s=s, c=len(cr)))
        for p in cr:
            obj[R.S(*p)] = io[p]
        if cyc[(2*s-1, 2*s+2)]:
            wcyc.append(cyc[(2*s-1, 2*s+2)])
    sing = []
    for s in range(1, k + 1):
        p = (2*s-1, 2*s+1)
        sing.append(int(p in cp))
        if p in cp:
            obj[R.S(*p)] = io[p]
    Wd = R.lp_value(obj, wcyc)
    par, U = R.family_lp_from_path(g, R.parity_faces(k))
    Z0 = sum(b['v'] for b in blocks) + Wd
    return dict(k=k, U=U, par=round(par, 6), Wd=round(Wd, 6), Z0=round(Z0, 6), blocks=blocks, diag=diag, sing=sing)

if __name__ == '__main__':
    d, out = sys.argv[1], sys.argv[2]
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
    seen = set(); res = []; perV = collections.Counter()
    for fn in sorted(glob.glob(os.path.join(d, 'walk_*.json'))):
        D = json.load(open(fn))
        for st in D.get('tight', []):
            key = json.dumps(st['g'])
            if key in seen:
                continue
            seen.add(key)
            g = [tuple(Fr(x) for x in v) for v in st['g']]
            V = len(g) + 1
            if perV[V] >= cap:
                continue
            perV[V] += 1
            r = analyse(g); r['V'] = V; r['file'] = os.path.basename(fn); r['g'] = st['g']; r['stored_v'] = st['v']
            res.append(r)
    json.dump(res, open(out, 'w'))
    print('states', dict(perV))
