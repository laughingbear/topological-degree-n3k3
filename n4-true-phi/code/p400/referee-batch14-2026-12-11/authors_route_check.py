"""Run the AUTHORS' own kill check (walk392.exact_signs -> face385.Face -> reviewed I.game_dp, and the float route
walk378.chi_vec_from_coords) on a certificate file.  Run from inside the package's run/ folder (after sh setup.sh).
usage: (cd PKG/run && python3 /path/authors_route_check.py CERT.json)"""
import sys, os, json, itertools
from fractions import Fraction as Fr
sys.path.insert(0, 'p392'); sys.path.insert(0, 'p385'); sys.path.insert(0, 'p378')
import numpy as np
import walk392 as WK, walk378 as W, face385 as F
I = W.I
c = json.load(open(sys.argv[1]))
for i, cert in enumerate(c['certs']):
    N = cert['N']; tix = W.tix_of(N)
    g_dec = [[Fr(x) for x in p] for p in cert['g']]
    ex = np.zeros(len(tix), dtype=np.int8)
    for (a, b, cc), j in tix.items():
        A, B, C = g_dec[a], g_dec[b], g_dec[cc]
        d = A[0] * (B[1] * C[2] - B[2] * C[1]) - A[1] * (B[0] * C[2] - B[2] * C[0]) + A[2] * (B[0] * C[1] - B[1] * C[0])
        assert d != 0; ex[j] = 1 if d > 0 else -1
    ex2 = WK.exact_signs([[float(x) for x in p] for p in cert['g']], tix)
    fl = W.chi_vec_from_coords(np.array([[float(x) for x in p] for p in cert['g']]), tix)
    fc = F.Face(ex, N, tix); g = int(I.game_dp(fc.A, fc.k, W.BT, W.WT))
    print('cert %d: k %d  decimal-exact == walk392.exact_signs(float) %s == float route %s ; authors reviewed game_dp %d ; face385 U0 %d'
          % (i, fc.k, bool((ex == ex2).all()), fl is not None and bool((fl == ex).all()), g, fc.U0))
