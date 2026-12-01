# control of the referee's encoder: chirotope of random real configurations imposed -> SAT at K = -deg, UNSAT at K = -deg+1
import sys, random, itertools
from myref import *; from myenc import MyEnc, solve
rng = random.Random(7); ok = n = 0
for trial in range(60):
    V = rng.randint(7, 11); h = rng.randint(1, 4); P = randpts(V, rng); U = tuple(sorted(rng.sample(range(V), h))); L = lift(P)
    d = -deg(twist(L, U), randu(rng)); chi = chirotope(L); res = []
    for K in (d, d + 1):
        E = MyEnc(V); E.radon(); E.allgp() if V <= 9 else None; E.demand(U, K)
        res.append(solve(E, 'g4', assumptions=[E.var[S] * c for S, c in chi.items()])[0])
    n += 1; ok += res == [True, False]
    if res != [True, False]: print('FAIL', V, U, d, res)
print(f'my encoder: {n} random real configurations (any sign of deg), SAT at K=-deg and UNSAT at K=-deg+1 in {ok}')
