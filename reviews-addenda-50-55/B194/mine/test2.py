import sys, random, itertools, time
from math import comb
from degcheck import *
seed = int(sys.argv[1]); V = int(sys.argv[2]); nshapes = int(sys.argv[3]); steps = int(sys.argv[4])
rng = random.Random(seed)
viol = []; best = {}; stats = {'maps': 0, 'zindep_fail': 0, 'M0': 0}
def rand_vec(): return [rng.randint(-6, 6) for _ in range(4)]
def ok_deg(X, F, C, zs):
    ds = [degree(X, F, C, z) for z in zs]
    if None in ds: return None
    if len(set(ds)) > 1: stats['zindep_fail'] += 1; print("Z-DEPENDENCE", ds)
    return ds[0]
for s in range(nshapes):
    X, F = rand_shape(V, 4 if V < 9 else 6, rng)
    E, M, E3, E4, E6, Odd = edge_stats(V, F)
    if M == 0: stats['M0'] += 1
    zs = [rand_vec() for _ in range(3)]
    C = [rand_vec() for _ in range(V)]
    d = ok_deg(X, F, C, zs)
    while d is None:
        C = [rand_vec() for _ in range(V)]; zs = [rand_vec() for _ in range(3)]; d = ok_deg(X, F, C, zs)
    # hill climb on |d|
    for it in range(steps):
        C2 = [c[:] for c in C]; C2[rng.randrange(V)] = rand_vec()
        d2 = ok_deg(X, F, C2, zs)
        if d2 is None: continue
        stats['maps'] += 1
        if abs(d2) >= abs(d): C, d = C2, d2
        b = six_bounds(V, M, E3, E4, Odd, d2)
        if not b[0] or not all(b): viol.append((X, C2, zs, d2, b))
        if M == 0 and not (192*abs(d2) <= 32*V*V - 112*V - 10*E4 - 5*E6): viol.append(('E6', X, C2, d2))
    best[s] = (abs(d), M, E3, E4, E6)
print("V", V, "shapes", nshapes, "maps tested", stats['maps'], "M=0 shapes", stats['M0'], "z-dependence", stats['zindep_fail'])
print("max |d| found", max(b[0] for b in best.values()), "Theorem-1 cap (2V^2-7V-M)/12 for M=0:", (2*V*V-7*V)/12)
print("violations", len(viol))
for v in viol[:3]: print(v)
