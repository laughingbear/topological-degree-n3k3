import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from omega_rev import analyse
sys.path[:0] = ['/home/claude/omega', '/home/claude/w15', '/home/claude/w15/lib', '/home/claude/review78', '/home/claude/review78/rev']
which = sys.argv[1]
keys = ['label', 'n', 'x', 'ND', 'Omega_min', 'Omega_max', 'tau', 'Sphi', 'SNmOutW', 'I_Hprime_Z', 'loop_identity_fail', 'loc_mismatch_M_vs_M2', 'F1_ok', 'jump_tplus_minus_tminus', 'feasible']
def emit(H, qs, label, seed=0):
    try:
        R = analyse(H, qs, seed=seed)
    except Degen as e:
        print(json.dumps({'label': label, 'degen': str(e)}), flush=True); return
    R['label'] = label
    print(json.dumps({k: R.get(k) for k in keys}), flush=True)
if which == 'run1':
    import mycert
    for s in range(int(sys.argv[2]), int(sys.argv[3])):
        n = [6, 7, 8, 9][s % 4]; H, qs = mycert.instance(n, 9000 + s); emit(H, qs, f'rand n={n} seed={9000+s}', s)
elif which == 'recrand':
    from r69 import rec
    for n in (9, 11, 13, 15):
        for seed in (1, 2, 3):
            rng = random.Random(seed); H = rec(n, rng); qs = [rvec(rng, 10**6) for _ in range(n)]
            emit(H, qs, f'rec:{n}:rand seed={seed}', seed)
elif which == 'cex':
    L = [json.loads(l) for l in open('/home/claude/review79/code/allcex.jsonl')]
    for i, d in enumerate(L):
        emit([tuple(p) for p in d['H']], [tuple(q) for q in d['q']], f'L1cex#{i}', i)
elif which == 'minap':
    from r69 import randP
    from memb import min_apexes_small
    from f14 import xH
    for n, a, b in ((10, 0, 6), (12, 0, 6), (14, 0, 4)):
        for s in range(a, b):
            rng = random.Random(1000*n + s); H = randP(n, rng)
            if xH(H, rng) < 0: H = [(-p, q, r, t) for (p, q, r, t) in H]
            qs, _ = min_apexes_small(H, rng)
            emit(H, qs, f'rand{n}:min seed={s}', s)
