"""Extras for rule 4 and loose ends.
(a) the one Gauss run of 02 that was not certified at m <= 512: redo with m up to 4096;
(b) weaker hypothesis: only the FACET minors D_ij nonzero (a non-facet minor is made zero on purpose);
(c) V = 5 (the simplex), random maps;
(d) the bound |deg| <= #facets/2 and the count of points for the fan chain.
"""
import json, random
import numpy as np
from itertools import combinations
from lib import (det, sgn, gale_facets, orient, n0, lk_exact, fan_chain, cone_chain, neg, random_u,
                 random_vertex_map)
from checks import full_check, verdict
import gauss

rng = random.Random(7); nrng = np.random.default_rng(7)

print("(a) uncertified Gauss runs of 02_theorem_random, redone with finer subdivision")
rows = json.load(open("out/02_theorem_random.json"))
for r in rows:
    if not all(r["gauss_certified"]):
        g = gauss.lk_numeric(r["C"], neg(r["C"]), nrng, m0=256, mmax=4096)
        print(f"    V = {r['V']}, family {r['fam']}, deg = {r['deg']}, exact lk = {r['lk_fan0']}: "
              f"Gauss = {[round(float(v), 7) for v, _, _ in g]}, m = {[m for _, m, _ in g]}, "
              f"certified = {[bool(mg > 0) for _, _, mg in g]}")

print("(b) only facet minors nonzero: C_6 := a C_0 + b C_2 + c C_4 (so the non-facet minor {0,2,4,6} vanishes)")
done = 0
while done < 12:
    V = rng.choice([8, 9, 10, 11])
    C = random_vertex_map(V, rng)
    a, b, c = (rng.choice([-3, -2, -1, 1, 2, 3]) for _ in range(3))
    C[6] = [a * x + b * y + c * z for x, y, z in zip(C[0], C[2], C[4])]
    F = gale_facets(V)
    if any(det([C[v] for v in G]) == 0 for G in F):
        continue
    assert det([C[0], C[2], C[4], C[6]]) == 0
    o = orient(F)
    s = {G: o[G] * sgn(det([C[v] for v in G])) for G in F}
    vals = set()
    k = 0
    while k < 4:
        try:
            u = random_u(rng); vals.add(n0(F, s, C, u)[0]); vals.add(n0(F, s, C, [-x for x in u])[0]); k += 1
        except ValueError:
            pass
    lks = []
    while len(lks) < 2:
        try:
            lks.append(lk_exact(C, neg(C), cone_chain(C, random_u(rng, 50)))[0])
        except ValueError:
            pass
    try:
        fan = lk_exact(C, neg(C), fan_chain(C, 0))[0]
    except ValueError:
        fan = "fan chain not transversal"
    g = gauss.lk_numeric(C, neg(C), nrng)
    print(f"    V = {V}: n_0 values {sorted(vals)}; exact lk (cones from 2 random apexes) {lks}; fan from C_0: {fan}; "
          f"Gauss {[round(float(v), 6) for v, _, _ in g]}")
    assert len(vals) == 1 and all(l == 2 * list(vals)[0] for l in lks)
    done += 1

print("(c) V = 5, 20 random maps")
t = {}
for _ in range(20):
    r = full_check(random_vertex_map(5, rng), rng, nrng)
    v = verdict(r); t[(r["deg"], v)] = t.get((r["deg"], v), 0) + 1
print("    (deg, relation): count ->", t)

print("(d) all cases of 02: |deg| <= #facets/2 = V(V-3)/4 and #points of the fan chain is even")
print("    max |deg| / (V(V-3)/4):", max(abs(r["deg"]) / (r["V"] * (r["V"] - 3) / 4) for r in rows),
      "; fan-chain point counts all even:", all(r["pts_fan0"] % 2 == 0 for r in rows),
      "; fan-chain point count != 2*covering facets in", sum(r["pts_fan0"] != 2 * r["covering_facets"] for r in rows), "cases (allowed: different chain)")
