# Referee B4, part 3: the record says the seven-sign potential has label counts 61 C / 39 B / 25 D / 3 A over the 128 patterns.
# The least seven-sign potential has 56 C / 57 B / 12 D / 3 A (b4_registers.py). Which valid seven-sign potentials exist?
# Computes the least and the greatest sign-determined potential and checks both edge by edge.
import itertools, collections, os, numpy as np
here = os.path.dirname(os.path.abspath(__file__)); Z = np.load(os.path.join(here, "b4_chain.npz"))
TAU, src, dst, w = Z["TAU"], Z["src"], Z["dst"], Z["w"].astype(np.int64); NS = 2 * len(TAU); d = 2 * w - 3; J = 10
S6 = list(itertools.combinations((0, 1, 2, 3, 4, J), 4)); names = [''.join('J' if x == J else str(x) for x in S) for S in S6] + ['045J']
F = np.zeros((NS, 16), np.int8); F[:, :15] = np.repeat(TAU, 2, axis=0); F[:, 15] = np.tile([1, -1], len(TAU))
c7 = [names.index(x) for x in ['012J', '023J', '034J', '045J', '0234', '234J', '024J']]
k = np.zeros(NS, np.int64)
for i, c in enumerate(c7): k |= ((F[:, c] > 0).astype(np.int64) << i)
u, inv = np.unique(k, return_inverse=True); inv = inv.ravel(); a, b = inv[src], inv[dst]; n = len(u)
lab = {(-3, 0): 'A', (-1, 0): 'B', (1, 0): 'C', (1, 2): 'D'}
def valid(O, E): return bool((O <= 1).all() and (E >= 0).all() and (E <= 2).all() and (O[b] >= E[a] + d).all() and (E[b] >= O[a] + d).all())
O = np.full(n, -10**6, np.int64); E = np.zeros(n, np.int64)
while True:
    O2 = O.copy(); E2 = E.copy(); np.maximum.at(O2, b, E[a] + d); np.maximum.at(E2, b, O[a] + d)
    if (O2 == O).all() and (E2 == E).all(): break
    O, E = O2, E2
print("least seven-sign potential: valid", valid(O, E), collections.Counter(lab.get((x, y), (x, y)) for x, y in zip(O.tolist(), E.tolist())))
Og = np.ones(n, np.int64); Eg = np.full(n, 2, np.int64)
while True:
    lo = np.full(n, 10**6, np.int64); le = np.full(n, 10**6, np.int64)
    np.minimum.at(le, a, Og[b] - d); np.minimum.at(lo, a, Eg[b] - d)
    E2 = np.minimum(Eg, le); O2 = np.minimum(Og, lo); E2 -= E2 % 2; O2 -= (O2 - 1) % 2
    if (O2 == Og).all() and (E2 == Eg).all(): break
    Og, Eg = O2, E2
print("greatest seven-sign potential: valid", valid(Og, Eg), collections.Counter(lab.get((x, y), (x, y)) for x, y in zip(Og.tolist(), Eg.tolist())))
free = int(((O != Og) | (E != Eg)).sum())
print("patterns where least and greatest differ:", free)
# a 'pattern -> label' table for the least potential, grouped by the four row bits r1 r2 r3 r4 = chi(012J), chi(023J), chi(034J), chi(045J)
print("least potential by row bits (r1 r2 r3 r4 as +/-) -> labels over the 8 values of (0234, 234J, 024J):")
for rb in itertools.product((1, 0), repeat=4):
    row = []
    for ex in itertools.product((1, 0), repeat=3):
        key = sum(v << i for i, v in enumerate(rb + ex)); i_ = int(np.nonzero(u == key)[0][0]); row.append(lab[(int(O[i_]), int(E[i_]))])
    print("   ", ''.join('+' if v else '-' for v in rb), ''.join(row))
np.savez(os.path.join(here, "b4_potential7.npz"), patterns=u, O=O, E=E, Og=Og, Eg=Eg)
