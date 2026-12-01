# R6: what do the "(R) only" answers actually use?  (referee's encoder)
#  glued     : one sign per 4-subset (the encoding of the claims), with or without the (R) clauses
#  unglued   : every 5-set Q has its OWN signs for its five 4-subsets (so the only thing two fan statements can
#              share is "the same five points"), with (R) on each 5-set.  This is the literal reading of R6:
#              "two assertions about the same five points must agree", no relation between different 5-sets.
import itertools, sys
from myenc import MyEnc, solve
from myref import permsign
from my_results import classes
class Unglued(MyEnc):
    def __init__(self, V):
        super().__init__(V); self.v5 = {}
    def lit5(self, Q, T, N):
        key = (Q, tuple(sorted(T)))
        if key not in self.v5: self.v5[key] = self.new()
        return self.v5[key] * permsign(T) * (-1) ** len(set(T) & set(N))
    def radon(self):
        for Q in itertools.combinations(range(self.V), 5):
            a = [self.lit5(Q, Q[:i] + Q[i + 1:], ()) * (1 if i % 2 == 0 else -1) for i in range(5)]
            self.cl.append(a); self.cl.append([-x for x in a])
    def fan(self, u, N, side):
        key = (u, tuple(sorted(N)), side)
        if key in self.T: return self.T[key]
        V = self.V; apex, q = (u - side) % V, (u + side) % V; out = []
        for i in range(2, V - 2):
            j = (u + i) % V; G = self.byset[frozenset((apex, u, j, (j + 1) % V))]; Q = tuple(sorted(set(G) | {q})); s = self.lit5(Q, G, N)
            c = self.new(); diffs = []
            for t in range(4):
                if G[t] == u: continue
                T = list(G); T[t] = q; r = self.lit5(Q, T, N); e = self.new()
                self.cl += [[-e, r, s], [-e, -r, -s], [e, r, -s], [e, -r, s]]; diffs.append(e)
            self.cl += [[-c, e] for e in diffs] + [[c] + [-e for e in diffs]]
            p = self.new(); m = self.new(); self.cl += [[-p, c], [-p, s], [p, -c, -s], [-m, c], [-m, -s], [m, -c, s]]; out.append((p, m))
        self.T[key] = out; return out
def st(V, U, K, kind):
    E = Unglued(V) if kind == 'unglued+(R)' else MyEnc(V)
    if kind != 'glued, no (R)': E.radon()
    E.demand(U, K); return 'SAT' if solve(E, 'cd19')[0] else 'UNSAT'
kinds = ('glued+(R)', 'glued, no (R)', 'unglued+(R)')
print('Lemma W (h = 1), K = b + 1:')
for V in (7, 8, 9, 10): print(f'  V={V}:', {k: st(V, (0,), (V - 3) // 2 + 1, k) for k in kinds}, flush=True)
print('pairs, K = 2b (the calibration R3):')
for V in (7, 8, 9, 10):
    for dist in range(1, V // 2 + 1): print(f'  V={V} distance={dist}:', {k: st(V, (0, dist), 2 * ((V - 3) // 2), k) for k in kinds}, flush=True)
print('triples, K = 3b - 1 (R4 / Proposition T1):')
for V in (8, 10):
    for U in classes(V, 3): print(f'  V={V} U={U}:', {k: st(V, U, 3 * ((V - 3) // 2) - 1, k) for k in kinds}, flush=True)
print('triples, K = 3b (trivial bound from Lemma W is 3b):')
for V in (8, 10):
    for U in classes(V, 3): print(f'  V={V} U={U}:', {k: st(V, U, 3 * ((V - 3) // 2), k) for k in kinds}, flush=True)
