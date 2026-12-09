# P318 (2026-12-09 ~10:32 PT, Fable 5.2, exploratory; real vectors). Two checks.
# (1) ROUND TRIP: w(J,K) + w(K,L) = w(J,L) + lk, lk = signed number of octagon edges 0-1-...-7-0 piercing the triangle (-J,-K,-L).
# (2) FLAT LIMIT: base on a 2-sphere (hyperplane H) + eps*heights, J north of H, K south, x = point where the segment JK meets H:
#     gain(J->K) = -e*D(-x), gain(K->J) = +e*D(-x), D = degree of the planar fan (0,i,i+1), i = 1..6, at the direction -x, where
#     e = -det(frame b1,b2,b3,nu) = +-1 (the sign depends on the orientation of the frame in which D is computed; cold review, C4).
#     For the witness base numpy's SVD frame has determinant -1, so e = +1 there; the check below computes e from the frame.
import json, numpy as np
from p316_fan import col_gains, pierce
P = np.array(json.load(open('../witnesses/p316_realised_configs.json'))['k5|.+-+-+']['vectors'])[:8]; r = np.random.default_rng(318)
def w_arc(P, J, K): return sum(col_gains(P, np.array([J, K]))[0])
cnt = {}; n1 = 3000
for t in range(n1):
    Pb = r.standard_normal((8, 4)) if t % 2 else P + 0.3 * r.standard_normal((8, 4)); J, K, L = r.standard_normal((3, 4))
    key = (w_arc(Pb, J, K) + w_arc(Pb, K, L) - w_arc(Pb, J, L), sum(pierce(-J, -K, -L, Pb[v], Pb[(v+1) % 8]) for v in range(8))); cnt[key] = cnt.get(key, 0) + 1
print("round trip (lhs, lk) counts:", dict(sorted(cnt.items())), "| mismatches:", sum(c for (a, b), c in cnt.items() if a != b))
Bq = np.linalg.svd(P)[2]; b3, nrm = Bq[:3], Bq[3]; p3 = P @ b3.T; hts = P @ nrm
e = -int(np.sign(np.linalg.det(Bq)))   # frame orientation (cold review, C4): gain(N->S) = -e*D(-x), gain(S->N) = +e*D(-x)
def D(y):
    tot = 0
    for i in range(1, 7):
        M = np.array([p3[0], p3[i], p3[i+1]]).T
        if np.all(np.linalg.solve(M, y) > 0): tot += int(np.sign(np.linalg.det(M)))
    return tot
Pf = p3 @ b3 + 1e-3 * (hts / np.abs(hts).max())[:, None] * nrm; c2 = {}; Dv = {}
for t in range(3000):
    j3, k3 = r.standard_normal((2, 3)); sJ, sK = r.uniform(0.3, 1), -r.uniform(0.3, 1); J = j3 @ b3 + sJ * nrm; K = k3 @ b3 + sK * nrm
    tt = -sK / (sJ - sK); d = D(-(tt * j3 + (1 - tt) * k3)); Dv[d] = Dv.get(d, 0) + 1
    key = (w_arc(Pf, J, K) + e * d, w_arc(Pf, K, J) - e * d); c2[key] = c2.get(key, 0) + 1
print("flat limit eps=1e-3: (gain(N->S) + e*D, gain(S->N) - e*D) counts [e = %d]:" % e, c2, "| D values:", dict(sorted(Dv.items())))
