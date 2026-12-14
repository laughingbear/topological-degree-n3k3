"""Item 2(c) part 1 (OWN): the sign convention of the 2D model checked from first principles.
(a) random rational planar paths and heights: X(h) by the pair formula == x computed in R^4 from determinants and cone membership
    (Addendum 28 definition), pair by pair (s_t == iota*eta, and +M in cone <=> alpha.h > 0);
(b) the pair formula == context/referee-batch4-model2d.pair_table (float) on the same paths (crossing set, alpha direction, iota).
usage: python code/t0_model_check.py [ntrials]      (from the unpacked zip root)"""
import sys, os, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib15 import *
import numpy as np
log = logger(os.path.join(ROOT, 'out', 't0_model_check.log'))
log('# command: python code/t0_model_check.py ' + ' '.join(sys.argv[1:]))
nt = int(sys.argv[1]) if len(sys.argv) > 1 else 60
rng = random.Random(150)
sys.path.insert(0, os.path.join(ROOT, 'oracle'))
# model2d imports ref4lib (not shipped); give it a minimal stand-in for the two helpers pair_table does not need
import types; shim = types.ModuleType('ref4lib'); shim.__dict__.update(dict(np=np)); sys.modules['ref4lib'] = shim
import model2d as M2
tot = dict(paths=0, pairs=0, crossing=0, X_eq_x=0, pair_eq=0, m2d_eq=0)
for t in range(nt):
    N = rng.choice([6, 8, 10, 12])
    G = [tuple(Fr(rng.randint(-999, 999), 1000) for _ in range(3)) for _ in range(N)]
    try: chirotope(G)
    except ValueError: continue
    P = crossing_pairs(G)
    if not P: continue
    h = [Fr(rng.randint(-999, 999), 1000) for _ in range(N)]
    try: X, eta = X_of_h(P, h)
    except ValueError: continue
    x4, per = check_4d(G, h)
    tot['paths'] += 1; tot['X_eq_x'] += (X == x4)
    ok = True
    crossset = {ij for ij, _, _ in P}
    for (ij, al, io), e in zip(P, eta):
        s, hit = per[ij]
        ok &= (hit != 0) and (s == io * e) and (hit == e)
    ok &= all(per[ij][1] == 0 for ij in per if ij not in crossset)
    tot['pair_eq'] += ok; tot['pairs'] += len(per); tot['crossing'] += len(P)
    # model2d (float)
    tab = M2.pair_table(np.array([[float(x) for x in g] for g in G]))
    ok2 = {ij for ij, v in tab.items() if v[0]} == crossset
    for ij, al, io in P:
        cr, alf, iof = tab[ij]
        a = np.array([float(al[l]) for l in (ij[0] - 1, ij[0], ij[1] - 1, ij[1])])
        ok2 &= (iof == io) and bool(np.all(np.sign(alf) == np.sign(a)))
    tot['m2d_eq'] += ok2
log('random rational paths (N in 6..12) with random heights:', tot)
log('RESULT: X(h) by the pair formula equals the R^4 count x on %d/%d paths; pair-by-pair (s_t = iota*eta, +M in cone <=> alpha.h > 0, '
    'non-crossing pairs never hit) on %d/%d; model2d.pair_table agrees (crossing set, alpha sign, iota) on %d/%d'
    % (tot['X_eq_x'], tot['paths'], tot['pair_eq'], tot['paths'], tot['m2d_eq'], tot['paths']))
