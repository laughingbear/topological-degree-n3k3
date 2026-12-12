"""Restricted LP: only cycles whose complement 6-set T has a run-shape in an allowed family.  V=9: all 864 U>=10 types."""
import sys, os, json, collections, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p354'))
import f9lib
from linlib import *
N = 8; S = Setting(N); sph = f9lib.load_spheres()
rows = json.load(open(os.path.join(H_, '..', 'p354', 'runF9_U10.json')))['rows']
def shape(Tc):
    runs = []; cur = 1
    for a, b in zip(Tc, Tc[1:]):
        if b == a + 1: cur += 1
        else: runs.append(cur); cur = 1
    runs.append(cur); return tuple(sorted(runs, reverse=True))
def restrict(A, allowed):
    fl = A['facets']; cyc = []
    for c in A['cycles']:
        E = fl[c[0]]
        for t in c: E &= fl[t]
        Tc = [v for v in range(N) if not E >> v & 1]
        if shape(Tc) in allowed: cyc.append(c)
    B = dict(A); B['cycles'] = cyc; return B
fams = {'6': {(6,)}, '6+33': {(6,), (3, 3)}, '6+33+42': {(6,), (3, 3), (4, 2)}, '6+33+42+222': {(6,), (3, 3), (4, 2), (2, 2, 2)}, '6+33+42+51': {(6,), (3, 3), (4, 2), (5, 1)},
        '6+33+42+321':{(6,), (3, 3), (4, 2), (3,2,1)}, 'all': None}
res = {f: collections.Counter() for f in fams}; mx = {f: 0 for f in fams}
for r in rows:
    nv, fac = sph[r['sphere']]; lab = r['labelling']
    A = S.analyse({sum(1 << lab[v] for v in F) for F in fac})
    for f, al in fams.items():
        v = phi_lin(A if al is None else restrict(A, al)); mx[f] = max(mx[f], v); res[f][(r['U'], round(v, 2))] += 1
for f in fams: print(f, 'max', mx[f], sorted(res[f].items()))
