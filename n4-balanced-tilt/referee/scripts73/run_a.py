import sys, random
from t73a import *
from r69 import rec, randP, screw
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
# (1) lune identity
bad = 0; nl = 0
for t in range(60):
    V = rng.randint(4, 10); P = randP(V, rng); K = randP(rng.randint(3, 9), rng)
    try: d, c = lune_test(P, K, rng)
    except Degenerate: continue
    nl += 1; bad += (d != c) and (d != -c); 
    if t < 3: print('lune', d, c)
print('lune tests', nl, 'bad(up to global sign)', bad)
# (4)+(5) quick
signs = set(); fails = []
for t in range(40):
    V = rng.randint(5, 10); P = randP(V, rng); K = randP(rng.randint(4, 10), rng)
    nS = rand_vec(rng, 10**6)
    try: R = split_test(P, K, nS, mode='T')
    except Degenerate: continue
    if R is None: continue
    if R['E'] != 0: signs.add(Fr(R['res'], R['E']))
    elif R['res'] != 0: fails.append(('res!=0,E=0', t))
    if not R['chain_ok'] or R['perj_excess'] > 0 or not R['cross_ok']: fails.append((t, R['chain_ok'], R['perj_excess'], R['cross_ok']))
print('T: res/E ratios', signs, 'fails', fails[:5])
