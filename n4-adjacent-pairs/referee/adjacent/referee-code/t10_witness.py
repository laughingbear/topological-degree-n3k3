# explicit witnesses, verified with the raw Fraction implementation (test-vector degree), independent of the tables
import random
from core import *
def S_raw(C, U, u=(3, 5, 7, 11)):
    return raw_deg(C, list(u)) - raw_deg(twist(C, mask(U)), list(u))
rng = random.Random(3)
# (1) Conjecture R as stated (no restriction on h): single block U = {0,1,2} at V = 6, bound h(V-2-h)/2 = 1.5
while True:
    m = gen(6, rng); T = Tab(m); d = np.abs(T.S[T.Ns ^ 0b000111] - T.S)
    if d.max() >= 2:
        N0 = int(d.argmax()); C = twist(m.C, N0); break
print('(1) V=6, U={0,1,2} (one block; Conjecture R hypothesis holds vacuously), bound 1.5:  C =', C, ' S(U) =', S_raw(C, (0, 1, 2)), ' (A1):', Map(C).S_order([0, 1, 2]))
# (1b) U = complement of an adjacent pair: S(U) = S(pair); bound h(V-2-h)/2 = 0 for h = V-2
m = gen(7, rng); T = Tab(m); d = np.abs(T.S[T.Ns ^ 0b0000011] - T.S); N0 = int(d.argmax()); C = twist(m.C, N0)
print('(1b) V=7, U={2,..,6} (block of 5), bound 0:  S(U) =', S_raw(C, (2, 3, 4, 5, 6)), ' = S({0,1}) =', S_raw(C, (0, 1)), ' C =', C)
# (2) Theorem Q hypothesis: Z with vertices at distance 2 from the pair. V = 7, U = {0,1,3,5}, Theorem Q bound would be 2
C = [[6, 9, 114, 848], [1, 12, 121, 1294], [-9, -22, -316, -3170], [202, -146, 487, 192], [-3, 13, -85, 644], [2, -6, 33, -296], [-3, 2, -14, 157]]
m = Map(C); T = Tab(m); best = (0, None)
for r in range(7):
    for s in (1, -1):
        U = tuple(sorted((s * u + r) % 7 for u in (0, 1, 3, 5))); d = np.abs(T.S[T.Ns ^ mask(U)] - T.S)
        if d.max() > best[0]: best = (int(d.max()), (U, int(d.argmax())))
U, N0 = best[1]; C2 = twist(C, N0)
print('(2) V=7, U =', U, '(a rotation of {0,1,3,5}: pair + two vertices at distance 2), h(V-2-h)/2 = 2:  S(U) =', S_raw(C2, U), ' C =', C2)
