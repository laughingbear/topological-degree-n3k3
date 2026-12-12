import sys, os, json, time, collections
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p354'))
import f9lib
from loclib import *
S = Setting(8); sph = f9lib.load_spheres(); t0 = time.time()
rows = json.load(open(os.path.join(H_, '..', 'p354', 'runF9_U10.json')))['rows']
fams = {'6+33': {(6,), (3, 3)}, '6+33+42': {(6,), (3, 3), (4, 2)}, 'all': None}
res = {f: collections.Counter() for f in fams}
for r in rows:
    nv, fac = sph[r['sphere']]; lab = r['labelling']
    A = S.analyse({sum(1 << lab[v] for v in F) for F in fac})
    for f, al in fams.items(): res[f][(r['U'], round(phi_loc(S, A, al), 2))] += 1
for f in fams: print(f, sorted(res[f].items()))
print(round(time.time() - t0, 1), 's')
