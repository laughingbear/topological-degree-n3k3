# lk_calib.py -- calibrate the non-sink linking number: Hopf-type geodesic polygons (A winds p times round a great circle,
# B winds q times round the orthogonal great circle) must give |lk| = p*q; compare crossing count, Gauss sum, and the sink sum.
import numpy as np
from lk_tools import lk_nonsink, sink_sum_closed, gauss_lk, stereo, geodesic_polyline
rng = np.random.default_rng(7)
def winding(n, p, plane, eps):
    th = 2*np.pi*p*np.arange(n)/n; X = np.zeros((n, 4)); X[:, plane[0]] = np.cos(th); X[:, plane[1]] = np.sin(th)
    X += eps*rng.standard_normal((n, 4)); return X/np.linalg.norm(X, axis=1, keepdims=True)
for (n, p, m, q) in [(3,1,3,1), (8,1,3,1), (8,3,8,3), (8,3,7,3), (5,2,5,2), (8,3,5,2), (6,1,4,1)]:
    A = winding(n, p, (0,1), 0.02); B = winding(m, q, (2,3), 0.02)
    lk, ok = lk_nonsink(A, B, rng); S = sink_sum_closed(A, B); Sm = sink_sum_closed(A, -B)
    print(f'A: {n}-gon winding {p}; B: {m}-gon winding {q}: expected |lk| = {p*q}; crossing/Gauss lk = {lk} (consistent {ok}); sink sum S(A,B) = {S}, S(A,-B) = {Sm}')
# random pairs: sink sum vs non-sink lk
agree = 0; tot = 0; conv = {}
for rep in range(300):
    A = rng.standard_normal((8, 4)); B = rng.standard_normal((rng.integers(3, 9), 4))
    lk, ok = lk_nonsink(A, B, rng)
    if not ok: continue
    S = sink_sum_closed(A, B); Sm = sink_sum_closed(A, -B); tot += 1
    key = ('S(A,B)=lk' if S == lk else '') + ('S(A,-B)=lk' if Sm == lk else '') + ('S(A,B)=-lk' if S == -lk else '')
    conv[key] = conv.get(key, 0) + 1
print('random octagon vs m-gon, consistent runs', tot, 'convention tallies', conv)
