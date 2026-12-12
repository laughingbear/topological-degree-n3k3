"""P358: exact rational certificates.  For each of the 864 labelled V = 9 types with U >= 10 (p354/runF9_U10.json): take the LP dual of the restricted
relaxation (6-windows + 3+3 blocks), round to small rationals, and verify EXACTLY (fractions) that
   iota = sum_q mu_q * a_q + r,   mu_q >= 0,   cost := 2 sum mu_q + sum |r_F|  <= 8,
where a_q is the +-1 alternating vector of a cyclically ordered even subset q of a cycle.  Then for every colouring eta with <= 2 changes around every cycle:
sum_H iota_F eta_F = sum mu_q (a_q . eta) + r . eta <= cost."""
import sys, os, json, time, collections
from fractions import Fraction as Fr
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p354'))
import f9lib
from loclib import *
N = 8; S = Setting(N); sph = f9lib.load_spheres(); FAM = {(6,), (3, 3)}
rows = json.load(open(os.path.join(H_, '..', 'p354', 'runF9_U10.json')))['rows']
def restrict(A):
    fl = A['facets']; cyc = []
    for c in A['cycles']:
        E = fl[c[0]]
        for t in c: E &= fl[t]
        if shape([v for v in range(N) if not E >> v & 1]) in FAM: cyc.append(c)
    B = dict(A); B['cycles'] = cyc; return B
out = []; costs = collections.Counter(); dens = collections.Counter(); fail = 0; t0 = time.time()
for r in rows:
    nv, fac = sph[r['sphere']]; lab = r['labelling']
    A = S.analyse({sum(1 << lab[v] for v in F) for F in fac}); fl = A['facets']; B = restrict(A)
    val, Q, mu = phi_lin(B, want_dual=True)
    res = [Fr(0)] * len(fl)
    for F, s in A['iota'].items(): res[fl.index(F)] = Fr(s)
    cost = Fr(0); used = []
    for a, q in enumerate(Q):
        for sgn, m in ((1, mu[2 * a]), (-1, mu[2 * a + 1])):
            if m > 1e-9:
                mf = Fr(m).limit_denominator(24); dens[mf.denominator] += 1; cost += 2 * mf; used.append((list(q), sgn, str(mf)))
                for p, t in enumerate(q): res[t] -= mf * sgn * (-1) ** p
    cost += sum(abs(x) for x in res)
    ok = cost <= 8 and cost >= r['phi_face']
    fail += not ok; costs[(r['U'], r['phi_face'], str(cost))] += 1
    out.append(dict(sphere=r['sphere'], labelling=lab, U=r['U'], phi_face=r['phi_face'], cost=str(cost), facets=fl, relations=used))
json.dump(out, open('out/certificates_V9_U10.json', 'w'))
print('types', len(rows), 'failures (cost > 8 or < Phi_face)', fail, 'denominators', dict(dens), round(time.time() - t0, 1), 's')
print('(U, Phi_face, exact cost):', sorted(costs.items()))
