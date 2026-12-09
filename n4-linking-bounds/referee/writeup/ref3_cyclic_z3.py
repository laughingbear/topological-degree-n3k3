#!/usr/bin/env python3
# ref3_cyclic_z3.py -- third, independent check of the cyclic-gain maxima of Theorem 25.7 (write-up referee, 2026-12-09).
# Written from the README's definitions only (section 1: sink; section 4/5: rows 1..n-2, cyclic columns; Lemma 25.2: 3-term GP).
# Solver: z3 (not python-sat); GP relations as direct Boolean formulas (no auxiliary equivalence variables); the gain as an
# integer sum of If-terms (no totalizer).  usage: ref3_cyclic_z3.py n m T   -> "SAT"/"UNSAT" for "cyclic gain >= T".
import sys, itertools, time
from z3 import Bool, Xor, Not, And, Or, If, Sum, Solver, sat
n, m, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
pts = list(range(n + m)); x = {S: Bool('x%s' % '_'.join(map(str, S))) for S in itertools.combinations(pts, 4)}
def chi(t):                                   # Bool: chi(t) = +1 for an ordered 4-tuple t
    inv = sum(t[i] > t[j] for i in range(4) for j in range(i + 1, 4)) % 2
    v = x[tuple(sorted(t))]; return Not(v) if inv else v
s = Solver(); t0 = time.time()
for six in itertools.combinations(pts, 6):
    for lam in itertools.combinations(six, 2):
        a, b, c, d = [p for p in six if p not in lam]
        P1 = (chi(lam + (a, b)) == chi(lam + (c, d)))          # product chi(.ab)chi(.cd) positive
        P2 = (chi(lam + (a, c)) != chi(lam + (b, d)))          # -chi(.ac)chi(.bd) positive
        P3 = (chi(lam + (a, d)) == chi(lam + (b, c)))          # chi(.ad)chi(.bc) positive
        s.add(Not(And(P1 == P2, P2 == P3)))                    # the three terms are not all of one sign
terms = []
for q in range(m):
    J, K = n + q, n + (q + 1) % m
    for i in range(1, n - 1):
        G = (i, i + 1, J, K); g = chi(G); subs = [chi(G[:a] + (0,) + G[a + 1:]) for a in range(4)]
        pos = And(g, *[Not(u) for u in subs]); neg = And(Not(g), *subs)
        terms.append(If(pos, 1, If(neg, -1, 0)))
s.add(Sum(terms) >= T)
r = s.check()
print(f"z3: n={n} m={m} cyclic gain >= {T}: {'SAT' if r == sat else 'UNSAT'}  [{time.time()-t0:.0f}s]", flush=True)
