"""Section 0, facets: exact check that every 'two disjoint cycle edges' 4-set is a facet of the convex hull of the
moment-curve points (all other points strictly on one side), that there are no other facets, and the count V(V-3)/2;
also for the polytopes with one or two vertices removed.  And the proof-sketch fact behind claim 7's sign statement:
eps_G = eta * (+1 if G does not wrap around, -1 if it contains both the first and last remaining vertex) with one eta."""
import sys
sys.path.insert(0, '/home/claude/referee')
from fractions import Fraction
from itertools import combinations
from ref_core import *
etas = set(); n = 0
for V in range(7, 14):
    P = {i: tuple(Fraction(i + 1, V) ** k for k in (1, 2, 3, 4)) for i in range(V)}
    sets = [()] + [(j,) for j in range(V)] + [(j, (j + 1) % V) for j in range(V)] + [(0, 3), (2, V - 1), (1, 5)]
    for S in sets:
        verts = tuple(i for i in range(V) if i not in S)
        F = set(facets_of(verts)); assert len(F) == len(verts) * (len(verts) - 3) // 2
        tab = eps_table(V, verts)
        for G in combinations(verts, 4):
            base = P[G[0]]
            rows = [tuple(P[g][k] - base[k] for k in range(4)) for g in G[1:]]
            sides = {sgn(det4(*rows, tuple(P[x][k] - base[k] for k in range(4)))) for x in verts if x not in G}
            is_facet = (len(sides) == 1 and 0 not in sides)
            assert is_facet == (G in F), (V, S, G)
            if is_facet:
                wrap = (verts[0] in G and verts[-1] in G and not (G[1] == verts[1] and G[2] == verts[-2] and len(verts) > 5 and False))
                # wrap-around facet: contains the cycle edge (last, first)
                wrap = (verts[0] in G and verts[-1] in G) and not ({verts[0], verts[1]} <= set(G) and {verts[-2], verts[-1]} <= set(G))
                etas.add(tab[G] * (-1 if wrap else 1)); n += 1
print("facets checked exactly:", n, " eta values:", etas)
