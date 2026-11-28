"""Rule 3 on random vertex maps, V = 5..14.  Families:
  R: random integer vectors in [-9,9]^4 (degrees are small);
  T: 'torus' maps C_k = round(10^4 (cos 2 pi a k/V, sin 2 pi a k/V, cos 2 pi b k/V, sin 2 pi b k/V)) + noise
     (larger |deg|);
  M: a family-R or -T map composed with a random integer matrix of NEGATIVE determinant and a random
     rotation/reflection of the cyclic labelling (both sides of the theorem must change accordingly).
Usage: python3 02_theorem_random.py [per_V]
"""
import sys, math, random, json
import numpy as np
from lib import random_vertex_map, is_vertex_map, det
from checks import full_check, verdict

per_V = int(sys.argv[1]) if len(sys.argv) > 1 else 5
rng = random.Random(4711)
nrng = np.random.default_rng(4711)


def torus_map(V):
    while True:
        a, b = rng.sample(range(1, V), 2)
        C = [[round(1e4 * math.cos(2 * math.pi * a * k / V)) + rng.randint(-300, 300),
              round(1e4 * math.sin(2 * math.pi * a * k / V)) + rng.randint(-300, 300),
              round(1e4 * math.cos(2 * math.pi * b * k / V)) + rng.randint(-300, 300),
              round(1e4 * math.sin(2 * math.pi * b * k / V)) + rng.randint(-300, 300)] for k in range(V)]
        if is_vertex_map(C):
            return C


def mutate(C):
    V = len(C)
    while True:
        M = [[rng.randint(-3, 3) for _ in range(4)] for _ in range(4)]
        if det(M) < 0:
            break
    D = [[sum(M[r][c] * v[c] for c in range(4)) for r in range(4)] for v in C]
    sh, refl = rng.randrange(V), rng.random() < 0.5
    idx = [(sh + (-k if refl else k)) % V for k in range(V)]
    return [D[i] for i in idx], refl


rows, tally = [], {}
print("fam  V  deg  lk(fan0) lk(fan V/2) lk(cone,rnd apex) lk(-G,G) lk(cone -u) pts/2cov  gauss(2 poles)   m   cert  LemA LemB selfX  relation")
for V in range(5, 15):
    for fam in "RTM":
        for t in range(per_V):
            if fam == "R":
                C = random_vertex_map(V, rng)
            elif fam == "T":
                C = torus_map(V)
            else:
                C0 = random_vertex_map(V, rng) if t % 2 else torus_map(V)
                d0 = full_check(C0, rng, nrng, numeric=False)["deg"]
                C, refl = mutate(C0)
            r = full_check(C, rng, nrng)
            v = verdict(r)
            if fam == "M":
                assert r["deg"] == -d0, ("deg did not flip under det<0 map", d0, r["deg"])
            tally[v] = tally.get(v, 0) + 1
            r.update(fam=fam, relation=v, C=C)
            rows.append(r)
            print(f"{fam}   {V:2d} {r['deg']:4d} {r['lk_fan0']:6d} {r['lk_fank']:9d} {r['lk_cone_random_apex']:12d} "
                  f"{r['lk_swapped_fan0']:12d} {r['lk_cone_minus_u']:9d}   {r['pts_cone_minus_u']:3d}/{2*r['covering_facets']:<3d}  "
                  f"{str(r['lk_gauss']):16s} {str(r['gauss_m']):10s} {str(all(r['gauss_certified'])):5s} "
                  f"{r['lemmaA_bad']:3d} {r['lemmaB_bad']:4d} {r['gamma_selfcross']:4d}   {v}", flush=True)

print()
print("TALLY of observed relation ('+': lk = +2 deg, '-': lk = -2 deg, '0': both zero):", tally)
print("cases:", len(rows), " max |deg|:", max(abs(r['deg']) for r in rows),
      " max integrality error of Gauss values:", max(r['gauss_int_err'] for r in rows),
      " uncertified Gauss runs:", sum(not all(r['gauss_certified']) for r in rows))
print("deg histogram:", {d: sum(r['deg'] == d for r in rows) for d in sorted(set(r['deg'] for r in rows))})
json.dump(rows, open("out/02_theorem_random.json", "w"))
