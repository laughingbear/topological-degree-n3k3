"""Cross-check the bundle's CNF slot encoder (xmix.Enc.slot) against the referee's Lemma M evaluator (lemmam.py)
on random sign functions, including twists, and the bundle's (R) clause against the definition.
Also: larger-|w| geometry check of lemmam.py on trig maps."""
import sys, itertools, numpy as np
sys.path.insert(0, '/home/claude/lstar_in/lstar')          # bundle (data under review), imported for comparison only
from xmix import Enc
from pysat.solvers import Minisat22
import lemmam as L

rng = np.random.default_rng(3)
bad = 0; n = 0
for V in (11, 13, 17):
    E = Enc(V)
    for trial in range(4):
        chi = L.Chi.random(V, rng)
        assum = [E.var[S] * chi.vals[S] for S in E.var]
        # pick slots: a few (u, j, N)
        cases = []
        for _ in range(40):
            u = int(rng.integers(V)); d = int(rng.integers(2, V - 2)); j = (u + d) % V
            N = tuple(int(x) for x in rng.choice([x for x in range(V) if x != u], size=int(rng.integers(0, 4)), replace=False))
            cases.append((u, j, N))
        ids = [E.slot(u, j, N) for (u, j, N) in cases]
        S = Minisat22(bootstrap_with=E.cl)
        assert S.solve(assumptions=assum)
        model = set(S.get_model())
        for (u, j, N), (p, m) in zip(cases, ids):
            val = (1 if p in model else 0) - (1 if m in model else 0)
            mine = L.slot(chi, u, j, N)
            n += 1
            if val != mine:
                bad += 1; print('ENCODER MISMATCH', V, u, j, N, val, mine)
        # also check p and m are *forced* (not merely consistent): try to flip each
        for (u, j, N), (p, m) in zip(cases[:10], ids[:10]):
            for lit in (p, m):
                forced_val = lit in model
                if S.solve(assumptions=assum + [-lit if forced_val else lit]):
                    bad += 1; print('ENCODER NOT FUNCTIONAL', V, u, j, N)
        S.delete()
print(f'xmix.Enc.slot vs referee Lemma M: {n} slot evaluations, mismatches = {bad}')

# (R) clause check: E.R(Q) forbids the five signs (-1)^i chi(Q \ Q_i) all equal
V = 9; E = Enc(V); Q = (1, 3, 4, 6, 8); E.R(Q)
S = Minisat22(bootstrap_with=E.cl)
viol = 0
for signs in itertools.product((1, -1), repeat=5):
    assum = [((-1) ** i) * signs[i] * E.var[tuple(q for q in Q if q != Q[i])] for i in range(5)]
    sat = S.solve(assumptions=assum)
    allequal = len(set(signs)) == 1
    if sat == allequal: viol += 1
print('(R) clause: 32 sign patterns, wrong =', viol)

# geometry check with larger |w| (trig maps, V = 13, 15, 17)
bad = 0; maxw = 0; n = 0
for V in (13, 15, 17):
    b = (V - 3) // 2; t = 2 * np.pi * np.arange(V) / V
    for trial in range(3):
        C = np.stack([np.cos(b * t), np.sin(b * t), np.cos((b + 1) * t), np.sin((b + 1) * t)], 1) + 0.02 * rng.standard_normal((V, 4))
        chi = L.Chi.from_map(C)
        N = tuple(int(x) for x in rng.choice(V, size=int(rng.integers(0, 3)), replace=False))
        CN = L.negate(C, N); d0 = L.deg(CN, rng=rng)
        for y in range(V):
            if y in N: continue
            geo = d0 - L.deg(L.negate(CN, (y,)), rng=rng); lm = L.w(chi, y, N); n += 1; maxw = max(maxw, abs(geo))
            if geo != lm: bad += 1; print('MISMATCH', V, y, N, geo, lm)
print(f'trig maps: {n} cases, max |w| = {maxw}, mismatches = {bad}')
