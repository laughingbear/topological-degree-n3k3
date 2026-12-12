import sys, os, json, time, collections, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p354'))
import f9lib
from linlib import *
S = Setting(8); sph = f9lib.load_spheres(); t0 = time.time()
rows = json.load(open(os.path.join(H_, '..', 'p354', 'runF9_U10.json')))['rows']
hist = collections.Counter(); histH = collections.Counter(); bad = 0
for r in rows:
    nv, fac = sph[r['sphere']]; lab = r['labelling']
    A = S.analyse({sum(1 << lab[v] for v in F) for F in fac})
    pl = phi_lin(A); ph = phi_lin(A, honly=True)
    bad += pl < r['phi_face'] - 1e-7
    hist[(r['U'], r['phi_face'], round(pl, 3))] += 1; histH[(r['U'], r['phi_face'], round(ph, 3))] += 1
print('rows', len(rows), 'lin<face violations', bad, round(time.time() - t0, 1), 's')
print('(U, Phi_face, Phi_lin):', sorted(hist.items()))
print('(U, Phi_face, Phi_Hlin):', sorted(histH.items()))
for t in (1, 2, 3, 4, 5, 6, 7):
    order = list(range(8 - t)) + list(range(7, 7 - t, -1)); A = S.analyse(S.cyclic(order))
    print('tail', t, 'U', A['U'], 'face', S.phi_face(A), 'lin', round(phi_lin(A), 3), 'Hlin', round(phi_lin(A, honly=True), 3))
