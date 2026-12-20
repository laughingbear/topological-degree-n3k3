import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from chain import Arr
from omega_rev import hp_crossings, analyse
sys.path[:0] = ['/home/claude/omega', '/home/claude/w15', '/home/claude/w15/lib', '/home/claude/review78', '/home/claude/review78/rev']
from r69 import randP
from memb import min_apexes_small
from f14 import xH
for n, s in ((10, 5), (12, 0), (12, 3), (14, 2)):
    rng = random.Random(1000*n + s); H = randP(n, rng)
    if xH(H, rng) < 0: H = [(-p, q, r, t) for (p, q, r, t) in H]
    qs, _ = min_apexes_small(H, rng)
    arr = Arr(H, qs, 0); r = rvec(random.Random(3), 10**7)
    locs = {}
    for M in (10**6, 10**9, 10**12, 10**18):
        cr = hp_crossings(H, qs, pushoff(H, M), r)
        locs[M] = [(k, l, io, inW, ts, arr.locate(k, c)) for k in range(n) for (l, io, inW, ts, c) in cr[k] if l not in (k, (k-1)%n, (k+1)%n)]
    for i, a in enumerate(locs[10**6]):
        b = locs[10**12][i]; c = locs[10**18][i]
        if a != b or b != c:
            k, l = a[0], a[1]
            print(n, s, 'k', k, 'l', l, 'M6', a[2:], 'M12', b[2:], 'M18', c[2:], 'face sv', arr.sub[a[5]][1:3], 'vs', arr.sub[b[5]][1:3])
    for M in (10**6, 10**12, 10**18):
        R = analyse(H, qs, M=M, M2=10**24, do_max=False)
        print('  M', M, 'Omega_min', R['Omega_min'], 'ND', R['ND'], 'mism vs 1e24', R['loc_mismatch_M_vs_M2'], 'I', R['I_Hprime_Z'], R['x'])
