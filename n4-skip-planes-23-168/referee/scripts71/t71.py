"""T1,T2,T3,T6,T7(i,ii) on a polygon collection. Exact integers."""
import sys, random, json
from fractions import Fraction as Fr
from r70 import *
from polys import collection
def betas(P, E):  return [crossings(P, j, E) for j in range(len(P))]
def signchange_beta(P, j):
    V = len(P); ks = [(j + 3 + 2*t) % V for t in range((V - 4)//2)]   # j+3, j+5, ..., j-3
    s = [plane_sign(P, j, P[k]) for k in ks]
    return sum(1 for a, b in zip(s, s[1:]) if a != b)
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 71)
mx = {}
def up(k, v, lab):
    if k not in mx or v > mx[k][0]: mx[k] = (v, lab)
n = 0; fails = []
for lab, P in collection(rng):
    V = len(P)
    try: R = lemmaS(P)
    except Degenerate: continue
    n += 1
    A, B = R['A'], R['B']; mu = [min(a, b) for a, b in zip(A, B)]; Smu = sum(mu)
    sgn = 1 if R['x'] > 0 else (-1 if R['x'] < 0 else 1)
    if V % 2 == 0:
        ev, od = halves(P); Ee, Eo = edges_of(ev), edges_of(od)
        be = betas(P, Ee); bo = betas(P, Eo)
        # T1 (j odd -> Gamma_ev has edge in P_j ; j even -> Gamma_od)
        for j in range(V):
            bj = be[j] if j % 2 else bo[j]
            if j % 2:
                if signchange_beta(P, j) != be[j]: fails.append(('T1-signchange', lab, j))
            up('T1 beta_j - mu_j (own half, j parity)', bj - mu[j], lab)
            up('T1x beta_j - mu_j (other half too)', max(be[j], bo[j]) - mu[j], lab)
        Bodd = [be[j] for j in range(1, V, 2)]; Bev = [bo[j] for j in range(0, V, 2)]
        # T2
        q_ev = Fr(sum(Bodd), 2) + Fr(V, 4) * min(Bodd) + Fr(3*V, 2)
        q_od = Fr(sum(Bev), 2) + Fr(V, 4) * min(Bev) + Fr(3*V, 2)
        up('T2 |x(ev)| - Qprime_bound', abs(R['xev']) - q_ev, lab); up('T2 |x(od)| - Qprime_bound', abs(R['xod']) - q_od, lab)
        up('T2s |x(ev)| - (1/2 Sb + V/4 minb) [no const]', abs(R['xev']) - Fr(sum(Bodd), 2) - Fr(V, 4)*min(Bodd), lab)
        up('T2s |x(od)| - (1/2 Sb + V/4 minb) [no const]', abs(R['xod']) - Fr(sum(Bev), 2) - Fr(V, 4)*min(Bev), lab)
        # T3
        mo = min(mu[j] for j in range(1, V, 2)); me = min(mu[j] for j in range(0, V, 2))
        up('T3 |sigma| - (Smu + 3V)', abs(R['sigma']) - Smu - 3*V, lab)
        up('T3a |sigma| - (Smu/2 + V/4(mo+me)) [no const]', abs(R['sigma']) - Fr(Smu, 2) - Fr(V, 4)*(mo+me), lab)
        up('T3 |x2| - (1.5Smu + 3.5V)', abs(R['x2']) - Fr(3*Smu, 2) - Fr(7*V, 2), lab)
        up('T3b |x2| - 3b - 3.5V', abs(R['x2']) - 3*R['b'] - Fr(7*V, 2), lab)
        up('T3c |x2| - 3b [no const]', abs(R['x2']) - 3*R['b'], lab)
        # T6
        lkeo = lk_fan(Ee, Eo)
        mo2 = [mu[j] + 2 for j in range(1, V, 2)]
        up('T6 |lk(ev,od)-lk(ev,-od)| - bound', abs(lkeo - R['lk_ev_aod']) - Fr(sum(mo2), 2) - Fr(max(mo2), 2), lab)
        # T7
        up('T7i |x(ev)| - 1/2 Sum beta_odd', abs(R['xev']) - Fr(sum(Bodd), 2), lab)
        up('T7i |x(od)| - 1/2 Sum beta_even', abs(R['xod']) - Fr(sum(Bev), 2), lab)
        up('T7ii s*x2 - (Smu/2 + V/4(mo+me))', sgn*R['x2'] - Fr(Smu, 2) - Fr(V, 4)*(mo+me), lab)
        up('T7 sigma_signed - Smu/2 (x>=0 orient)', sgn*R['sigma'] - Fr(Smu, 2), lab)
        up('T7 |sigma| - Smu/2', abs(R['sigma']) - Fr(Smu, 2), lab)
        up('mpar excess (batch70 bound)', R['mpar_excess'], lab)
        if R['S1'] != 0: fails.append(('S1', lab))
    else:
        Q2 = skip_poly(P); E2 = edges_of(Q2); b2 = betas(P, E2)
        for j in range(V): up('T1odd beta_j(G2) - 2mu_j', b2[j] - 2*mu[j], lab)
        bound = Fr(sum(b2), 2) + Fr(V, 2)*min(b2) + Fr(5*V, 2)  # Q' with 5 touching edges
        up('T3odd |x(G2)| - Qprime(actual beta, +5V)', abs(R['x_G2']) - bound, lab)
        up('T3odd |x(G2)| - (Smu + V minmu + 5V)', abs(R['x_G2']) - Smu - V*min(mu) - 5*V, lab)
        up('T3odd |x(G2)| - (Smu + V minmu) [no const]', abs(R['x_G2']) - Smu - V*min(mu), lab)
        up('T3odd |x2| - (1.5Smu + 3V)', abs(R['x2']) - Fr(3*Smu, 2) - 3*V, lab)
        up('T3odd |x2| - 3b [no const]', abs(R['x2']) - 3*R['b'], lab)
        up('T3odd |msum/2| - (Smu/2 + V/2)', abs(Fr(R['msum'], 2)) - Fr(Smu, 2) - Fr(V, 2), lab)
        up('T7odd |x(G2)| - 1/2 Sum beta [no Y-term]', abs(R['x_G2']) - Fr(sum(b2), 2), lab)
        up('T7odd s*x2 - Smu/2', sgn*R['x2'] - Fr(Smu, 2), lab)
        if R['S3'] != 0: fails.append(('S3', lab))
print('polygons tested:', n, ' fails:', fails)
for k in sorted(mx): print(f'  max[{k}] = {float(mx[k][0]):.2f}  ({mx[k][1]})')
