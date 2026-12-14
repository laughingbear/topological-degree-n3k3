"""P409 descriptive: per-column and per-row excesses E_j(h*) = T_j(h*) - ceil((j-2)/2) at the maximising heights h* stored by peel409.py.
usage: python p409/excess409.py OUT.log peel409_*.json ...     (cwd math-lab/)"""
import sys, os, json, collections
H = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(H)
sys.path.insert(0, os.path.join(ROOT, 'referee-batch15', 'referee-batch15-2026-12-12', 'code'))
from lib15 import *
log = logger(sys.argv[1]); log('# command: python p409/excess409.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
tot = collections.Counter(); maxcol = collections.Counter(); maxrow = collections.Counter(); npaths = 0; worst = []
for fn in sys.argv[2:]:
    for r in json.load(open(fn)):
        if 'h' not in r: continue
        G = [tuple(Fr(z) for z in g) for g in r['g']]; h = [Fr(z) for z in r['h']]; N = len(G); n = N - 1
        P = crossing_pairs(G); X, eta = X_of_h(P, h); assert X == r['phi']
        Tc = collections.Counter(); Tr = collections.Counter()
        for (ij, al, io), e in zip(P, eta): Tc[ij[1]] += io * e; Tr[ij[0]] += io * e
        Ec = {j: Tc[j] - (j - 1) // 2 for j in range(3, n + 1)}          # ceil((j-2)/2) = (j-1)//2
        Er = {i: Tr[i] - (n - i) // 2 for i in range(1, n - 1)}          # row i has n-1-i cells, bound ceil((n-1-i)/2) = (n-i)//2
        assert sum(Ec.values()) == X - r['B'] == sum(Er.values())
        npaths += 1; mc = max(Ec.values()); mr = max(Er.values()); maxcol[mc] += 1; maxrow[mr] += 1
        pos = sum(v for v in Ec.values() if v > 0); tot[pos] += 1
        if mc >= 2 or mr >= 2: worst.append((fn.split('/')[-1], r['idx'], r['U'], r['phi'], r['B'], dict(Ec), dict(Er)))
log('%d paths (k = 4 sets and random N = 8, 9).  max column excess at h*: %s | max row excess: %s | total positive column excess: %s'
    % (npaths, sorted(maxcol.items()), sorted(maxrow.items()), sorted(tot.items())))
for w in worst: log('  excess >= 2: %s #%d U %d Phi %d B %d | columns %s | rows %s' % w)
log('done')
