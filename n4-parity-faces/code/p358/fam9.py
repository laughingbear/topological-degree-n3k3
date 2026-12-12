import sys, os, json, collections
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p354'))
import f9lib
from loclib import *
N = 8; S = Setting(N); sph = f9lib.load_spheres()
rows = json.load(open(os.path.join(H_, '..', 'p354', 'runF9_U10.json')))['rows']
def restrict(A, FAM):
    fl = A['facets']; cyc = []
    for c in A['cycles']:
        E = fl[c[0]]
        for t in c: E &= fl[t]
        if shape([v for v in range(N) if not E >> v & 1]) in FAM: cyc.append(c)
    B = dict(A); B['cycles'] = cyc; return B
for name, FAM in (('33', {(3, 3)}), ('33+42', {(3, 3), (4, 2)}), ('33+42+222', {(3, 3), (4, 2), (2, 2, 2)}), ('all but 6', {(3,3),(4,2),(2,2,2),(5,1),(3,2,1),(4,1,1),(2,2,1,1),(3,1,1,1)})):
    c = collections.Counter()
    for r in rows:
        nv, fac = sph[r['sphere']]; lab = r['labelling']
        A = S.analyse({sum(1 << lab[v] for v in F) for F in fac}); c[(r['U'], round(phi_lin(restrict(A, FAM)), 2))] += 1
    print(name, sorted(c.items()))
