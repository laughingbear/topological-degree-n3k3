"""Rule 2: facets of the cyclic polytope C(V,4), exact convex hulls of points on the moment curve.
Usage: python3 01_gale_hull.py
"""
import random
from fractions import Fraction
from lib import hull_facets, gale_facets, orient, perm_sign

rng = random.Random(20261128)


def moment(ts):
    return [[t, t ** 2, t ** 3, t ** 4] for t in ts]


print("V  #facets  V(V-3)/2  hull==pairs-of-disjoint-edges  simplicial  all-vertices  [parameter sets tried]")
for V in range(5, 17):
    results = []
    sets = [list(range(V)),
            sorted(rng.sample(range(-50, 50), V)),
            sorted(set(Fraction(rng.randint(-200, 200), rng.randint(1, 30)) for _ in range(3 * V)))[:V]]
    for ts in sets:
        assert len(ts) == V and all(a < b for a, b in zip(ts, ts[1:]))
        F, nonvert, simp = hull_facets(moment(ts))
        results.append((len(F), F == gale_facets(V), simp, not nonvert))
    assert len(set(results)) == 1
    n, eq, simp, allv = results[0]
    print(f"{V:2d} {n:7d} {V*(V-3)//2:9d}  {str(eq):5s}  {str(simp):5s}  {str(allv):5s}  [integers 0..V-1; random integers; random rationals]")
    assert eq and simp and allv and n == V * (V - 3) // 2

print()
print("Lemma B, purely combinatorial part: orientation from the README rule (o=+1 on first facet, all")
print("adjacencies checked) versus sign of the permutation sorting (i,i+1,j,j+1):")
for V in range(5, 17):
    F = gale_facets(V)
    o = orient(F)
    assert F[0] == (0, 1, 2, 3)
    bad = 0
    for i in range(V):
        for j in range(V):
            T = (i, (i + 1) % V, j, (j + 1) % V)
            if len(set(T)) == 4:
                if o[tuple(sorted(T))] * perm_sign(T) != 1:
                    bad += 1
    # adjacency census: neighbours of each facet across each of its 4 triangles, classified
    kinds = {}
    Fs = set(F)
    for i in range(V):
        for j in range(V):
            T = (i, (i + 1) % V, j, (j + 1) % V)
            if len(set(T)) != 4:
                continue
            for slot in range(4):
                rest = set(T) - {T[slot]}
                nb = [G for G in F if rest < set(G) and set(G) != set(T)]
                assert len(nb) == 1
                new = (set(nb[0]) - rest).pop()
                d = (new - T[slot]) % V
                kinds[(slot, d if d <= V // 2 else d - V)] = kinds.get((slot, d if d <= V // 2 else d - V), 0) + 1
    print(f"V={V:2d}: mismatches {bad};  (slot of removed vertex, new - old mod V): count ->", dict(sorted(kinds.items())))
    assert bad == 0
