import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from omega_rev import analyse, load
import coh_rev
from pages import min_pages
sys.path[:0] = ['/home/claude/omega', '/home/claude/w15', '/home/claude/w15/lib', '/home/claude/review78']
import coh
for f in ['best_W_18_7611', 'best_T5_18_7615', 'best_W_14_7611']:
    H0, _ = load('/home/claude/review79/code/' + f + '.json'); n = len(H0)
    # their construction (cohlp.py, seed 1)
    rng = random.Random(1); x = coh.xH(H0, rng); H = H0
    if x < 0: H = [(-a, b, c, e) for (a, b, c, e) in H0]; x = coh.xH(H, rng)
    r = coh.rand_vec(rng, 10**6); ws = [coh.min_page(H, k, rng)[1] for k in range(n)]
    for si, qs in enumerate(coh.systems(H, ws, r)):
        R = analyse(H, qs, mode='page', do_max=False)
        inc = sum(0 if coh_rev.coherent(H, qs, k, rvec(random.Random(9), 10**7), random.Random(k)) else 1 for k in range(n))
        print(json.dumps({'f': f, 'constr': 'theirs', 'sys': 'ab'[si], 'inc_mine': inc, 'x': R['x'], 'SP': R['SP'], 'tau': R['tau'], 'gap': R['x']-R['SP']-R['tau'], 'Omega_page': R['Omega_min'], 'ND': R['ND'], 'mism': R['loc_mismatch_M_vs_M2']}), flush=True)
    # mine
    rng = random.Random(3); rr = rvec(rng, 10**7); ws2, _ = min_pages(H, rng, rr)
    for si, qs in enumerate(coh_rev.systems(H, ws2, rr, rng)):
        R = analyse(H, qs, mode='page', do_max=False)
        inc = sum(0 if coh_rev.coherent(H, qs, k, rr, rng) else 1 for k in range(n))
        print(json.dumps({'f': f, 'constr': 'mine', 'sys': 'ab'[si], 'inc_mine': inc, 'x': R['x'], 'SP': R['SP'], 'tau': R['tau'], 'gap': R['x']-R['SP']-R['tau'], 'Omega_page': R['Omega_min'], 'ND': R['ND'], 'mism': R['loc_mismatch_M_vs_M2']}), flush=True)
