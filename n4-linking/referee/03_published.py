"""Rule 3 on the published systems in data/cyclic_systems.json (N = 7, 9, 11, 13; also 5 as a V = 5 test).
Usage: python3 03_published.py path/to/cyclic_systems.json
The JSON is read as data only.
"""
import sys, json, random
import numpy as np
from lib import hull_facets, cyclic_orders, gale_facets, orient, s_values, n0, random_u, is_vertex_map
from checks import full_check, verdict

data = json.load(open(sys.argv[1]))
rng = random.Random(99)
nrng = np.random.default_rng(99)

for key in sorted(data, key=int):
    e = data[key]
    N, A = e["N"], e["A"]
    C = [[e["C"][r][v] for r in range(4)] for v in range(N)]      # column v of the 4 x N matrix
    F, nonvert, simp = hull_facets(A) if N > 5 else ([tuple(sorted(set(range(5)) - {k})) for k in range(5)][::-1], [], True)
    F = sorted(F)
    print(f"N = {N}: published deg = {e.get('deg')};  conv(A): {len(F)} facets, simplicial = {simp}, non-vertices = {nonvert}")
    if nonvert:
        print("    (one point is not a vertex: not a cyclic polytope on N vertices; skipped, as in the note)")
        continue
    V = N
    orders = cyclic_orders(F, V)
    print(f"    cyclic orders p with p[0] = 0 for which the facets are the pairs of disjoint edges: {len(orders)}"
          f"   first: {orders[0]}   natural labelling 0..N-1 is one of them: {list(range(V)) in orders}")
    assert is_vertex_map(C)

    # degree in the ORIGINAL labelling, README normalisation (o = +1 on the lexicographically first facet)
    o = orient(F)
    s = s_values(F, o, C)
    vals, tries = set(), 0
    while tries < 6:
        try:
            vals.add(n0(F, s, C, random_u(rng))[0])
            tries += 1
        except ValueError:
            pass
    print(f"    deg, original labelling, o = +1 on first facet {F[0]}: {sorted(vals)}")

    # theorem in every recovered cyclic order (at most 4 shown for N = 5, 6 where there are many)
    for p in orders[:4]:
        Cp = [C[v] for v in p]
        r = full_check(Cp, rng, nrng)
        print(f"    order {p}: deg (o = +1 on {{p0,p1,p2,p3}} = {sorted(p[:4])}) = {r['deg']};  exact lk: fan0 {r['lk_fan0']}, "
              f"fan V/2 {r['lk_fank']}, cone(random apex) {r['lk_cone_random_apex']}, lk(-G,G) {r['lk_swapped_fan0']}, "
              f"cone(-u) {r['lk_cone_minus_u']} [{r['pts_cone_minus_u']} pts, {r['covering_facets']} covering facets];  "
              f"Gauss {r['lk_gauss']} (m = {r['gauss_m']}, certified {r['gauss_certified']});  "
              f"Lemma A violations {r['lemmaA_bad']}, Lemma B violations {r['lemmaB_bad']}, self-crossings {r['gamma_selfcross']};  "
              f"relation: {verdict(r)}")
    print(f"    (V-1)(V-3)/4 = {(V-1)*(V-3)/4},  (V-1)(V-3)/8 = {(V-1)*(V-3)/8}")
