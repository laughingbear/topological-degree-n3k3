# Item 1: own encoder; interface between consecutive columns; eps from geometry.
import sys, itertools
sys.path.insert(0, '/home/claude/review/my')
from ref_f6 import *

for V in (16, 20):
    eps = moment_eps(V)
    cells = [(i, i + 1, j, j + 1) for i in range(1, V) for j in range(i + 2, V - 1)]
    wrap = [G for G in eps if G not in set(cells)]
    print(f"V={V}: eps=+1 on all {len(cells)} staircase cells: {all(eps[G] == 1 for G in cells)}; "
          f"other facets ({len(wrap)}, all contain 0 and V-1 = wrap): {sorted(set(eps[G] for G in wrap))}, "
          f"all wrap? {all(0 in G and V - 1 in G for G in wrap)}")

V = 16
ch = Chirotope(V)
eps = moment_eps(V)
cols = {c: Column(ch, c, None, ch.nvar, eps) for c in (8, 9, 10, 11, 12)}
vs = {c: cols[c].chi_vars() for c in cols}
print("chi variables per column:", {c: len(v) for c, v in vs.items()})
shared = sorted(vs[9] & vs[10])
expected = sorted([T + (10,) for T in TRIPLES] + [(0, 6, 7, 10)] + list(SHAPES))
print(f"shared between columns 9 and 10: {len(shared)} variables")
print("  == 17 triples + {10} , (0,6,7,10), 6 anchors:", shared == expected)
print("  triples:", TRIPLES, len(TRIPLES))
print("  shared(9,11) == anchors only:", sorted(vs[9] & vs[11]) == sorted(SHAPES), " shared(9,12):", sorted(vs[9] & vs[12]) == sorted(SHAPES))
print("  shared(8,9) == same pattern at 9:", sorted(vs[8] & vs[9]) == sorted([T + (9,) for T in TRIPLES] + [(0, 6, 7, 9)] + list(SHAPES)))
# which 4-sets containing 10 but not 9 / 11 appear in column 9 / column 10 only (not shared)?
only9 = sorted(S for S in vs[9] - vs[10] if 10 in S)
only10 = sorted(S for S in vs[10] - vs[9] if 10 in S)
print("  4-sets with 10 used by column 9 but not column 10:", only9)
print("  4-sets with 10 used by column 10 but not column 9:", only10)
# variables chi(T, 10), T a 3-subset of {0..7}, that occur in NO column (free)
all_T = [T + (10,) for T in itertools.combinations(range(8), 3)]
free = [S for S in all_T if not any(S in v for v in vs.values())]
print(f"  of the {len(all_T)} 4-sets T+{{10}} (T in {{0..7}}): {len(free)} occur in no column, {len(all_T) - len(free)} occur = {len(shared) - 6}")
# clause count sanity
col = Column(ch, 9, 3, ch.nvar, eps)
print("column 9 with gain>=3:", len(col.cl), "clauses; relation 6-sets:", col.rel_sets)
