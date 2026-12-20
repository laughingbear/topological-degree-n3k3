import sys, random, json, time, glob
from fractions import Fraction as Fr
from t73a import *
from r70 import halves, skip_poly, AB_counts
from polys import collection
seed = int(sys.argv[1]); part = int(sys.argv[2]); nparts = int(sys.argv[3])
rng = random.Random(seed)
if len(sys.argv) > 4 and sys.argv[4] == 'big':
    from r69 import rec, screw
    from dbl import doubled
    r2 = random.Random(seed); coll = []
    for V in range(25, 42, 4): coll.append(('rec%d' % V, rec(V, r2)))
    for V in range(24, 41, 4): coll.append(('screwE%d' % V, screw(V, V//2-1, V//2-2, r2)))
    for nn in (11, 13, 15): coll.append(('dblfull%d' % nn, doubled(nn, nn, r2, 1e-2, 'next', base=rec(nn, r2))))
    for nn in (13, 17): coll.append(('dblhalf%d' % nn, doubled(nn, nn//2, r2, 1e-2, 'rand')))
    for f in sorted(glob.glob('/home/claude/review71/work/c71best*.json')):
        coll.append((f.split('/')[-1], [tuple(p) for p in json.load(open(f))['P']]))
else:
    coll = collection(random.Random(seed))
coll = [c for i, c in enumerate(coll) if i % nparts == part]
def maxabs(v): return max(abs(t) for t in v)
def tilt(n, rng): return addv(scal(10**4, n), rand_vec(rng, maxabs(n)))
stats = {}; fails = []; ntest = {'T': 0, 'S': 0}; ratios = set()
def up(k, v, lab):
    if k not in stats or v > stats[k][0]: stats[k] = (v, lab)
def check(R, lab, kind):
    global fails
    if R['E'] != 0: ratios.add(Fr(R['res'], R['E']))
    elif R['res'] != 0: fails.append((lab, kind, 'E=0 res!=0'))
    if not R['chain_ok']: fails.append((lab, kind, 'chain'))
    if R['perj_excess'] > 0: fails.append((lab, kind, 'perj', R['perj_excess']))
    if not R['cross_ok']: fails.append((lab, kind, 'cross'))
    s = abs(R['lkp'] + R['lkm'])
    if s > R['refined'] or R['refined'] > R['bound']: fails.append((lab, kind, 'main', s, R['refined'], R['bound']))
    if abs(R['E']) > R['m'] * R['r']: fails.append((lab, kind, 'E', R['E'], R['m'], R['r']))
    up(kind + ' |lk+E| - bound', s - R['bound'], lab)
    up(kind + ' |lk| - (bound + m r)', abs(R['lk']) - R['bound'] - R['m']*R['r'], lab)
    up(kind + ' |E| - m r', abs(R['E']) - R['m']*R['r'], lab)
t0 = time.time()
for lab, P in coll:
    V = len(P)
    try:
        A, B = AB_counts(P)
    except Degenerate: continue
    mu = [min(a, b) for a, b in zip(A, B)]
    # ---- Theorem T: H = Gamma, K = -Gamma perturbed
    K = pert([neg(p) for p in P], rng)
    mA = min(range(V), key=lambda j: A[j])
    sig = [rand_vec(rng, 10**6), tilt(vplane(P, mA), rng), tilt(vplane(P, rng.randrange(V)), rng)]
    for nS in sig:
        try: R = split_test(P, K, nS, mode='T')
        except Degenerate: continue
        if R is None: continue
        ntest['T'] += 1; check(R, lab, 'T(G,-G)')
        up('T(G,-G) |x| - (sumA/2 + m^2)  [Fable T-b, no const]', abs(R['lk']) - Fr(sum(A), 2) - R['m']**2, lab)
    # ---- Theorem T with K = -Gamma2 (skip polygon), our new x2 route
    if V % 2 == 0:
        ev, od = halves(P); K2s = [pert([neg(p) for p in ev], rng), pert([neg(p) for p in od], rng)]
    else:
        K2s = [pert([neg(p) for p in skip_poly(P)], rng)]
    # ---- Theorem S on halves
    Hs = []
    if V % 2 == 0:
        ev, od = halves(P)
        Hs.append(('ev', ev, [vplane(P, (2*k + 1) % V) for k in range(V//2)]))   # edge (p_2k, p_2k+2) = f_{2k+1}
        Hs.append(('od', od, [vplane(P, (2*k + 2) % V) for k in range(V//2)]))   # edge (p_2k+1, p_2k+3) = f_{2k+2}
    else:
        Q2 = skip_poly(P)   # edges (p_2k, p_2k+2) = f_{2k+1}
        Hs.append(('G2', Q2, [vplane(P, (2*k + 1) % V) for k in range(V)]))
    for nm, H, sph in Hs:
        n = len(H); HE = poly_edges(H)
        try:
            beta = [ncross(sph[j], HE) if True else 0 for j in range(n)]
        except Degenerate:
            beta = None
        K = pert([neg(p) for p in H], rng)
        try: bK = [ncross(sph[j], poly_edges(K)) for j in range(n)]
        except Degenerate: continue
        jm = min(range(n), key=lambda j: bK[j])
        for nS in [rand_vec(rng, 10**6), tilt(sph[jm], rng), tilt(sph[rng.randrange(n)], rng)]:
            try: R = split_test(H, K, nS, mode='S', sph=sph)
            except Degenerate: continue
            if R is None: continue
            ntest['S'] += 1; check(R, lab, 'S(H,-H)')
            up('S(H,-H) |x(H)| - (1/2 sum betaK + 3 m^2)', abs(R['lk']) - Fr(sum(R['cnt']), 2) - 3*R['m']**2, lab)
            up('S(H,-H) |x(H)| - 1/2 sum betaK  [GUESS no-Y]', abs(R['lk']) - Fr(sum(R['cnt']), 2), lab)
        # Theorem T applied to x2 = lk(Gamma, -Gamma2): K = union of K2s; done via each component
    print(lab, V, 'done', round(time.time() - t0), flush=True)
print('seed', seed, 'part', part, 'tests', ntest, 'ratios res/E', ratios, 'fails', len(fails), fails[:10])
for k in sorted(stats): print('  max[%s] = %s (%s)' % (k, float(stats[k][0]), stats[k][1]))
print('time', round(time.time() - t0))
