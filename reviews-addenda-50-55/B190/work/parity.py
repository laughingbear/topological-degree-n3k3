# Model with Radon splits only: each 6-set has one 3|3 split; Parity Lemma (PL): for disjoint triangle T and 4-set Q,
# T crosses an even number of the four triangles of Q (no segment crosses a tetrahedron when all edges are present).
import sys
from itertools import combinations
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def build(n, shadows, use_pl=True):
    pool = IDPool(); cl = []
    def X(T, six):  # var: in 6-set six the split is T | six - T  (T contains min(six))
        six = tuple(sorted(six)); T = tuple(sorted(T))
        if six[0] not in T: T = tuple(sorted(set(six) - set(T)))
        return pool.id((six, T))
    for six in combinations(range(n), 6):
        vs = [X(T, six) for T in combinations(six, 3) if six[0] in T]
        cl += CardEnc.equals(lits=vs, bound=1, vpool=pool).clauses
    for (T, B, others) in shadows:
        for p in others:
            if p in T or p in B: continue
            cl.append([X(tuple(T) + (p,), tuple(T) + tuple(B) + (p,))])
    if use_pl:
        for T in combinations(range(n), 3):
            rest = [e for e in range(n) if e not in T]
            for Q in combinations(rest, 4):
                lits = [X(T, T + tuple(sorted(set(Q) - {q}))) for q in Q]
                # even parity of 4 literals: forbid odd assignments
                from itertools import product
                for bits in product((0, 1), repeat=4):
                    if sum(bits) % 2 == 1:
                        cl.append([(-l if b else l) for l, b in zip(lits, bits)])
    return cl, pool

v, u, w, x, y, z, zp, a, b, c = range(10)
n = 10; R = range(n)
sh = [((v, u), (x, y, z), R), ((v, w), (x, y, zp), R), ((u, w), (a, b, c), R)]
cl, pool = build(n, sh)
s = Solver(name='cadical153', bootstrap_with=cl); print('generic case, splits + PL + shadows:', s.solve())
cl2, _ = build(n, sh[:2]); s2 = Solver(name='cadical153', bootstrap_with=cl2); print('control without uw:', s2.solve())
cl3, _ = build(n, sh, use_pl=False); s3 = Solver(name='cadical153', bootstrap_with=cl3); print('without PL:', s3.solve())
