"""Claim C: independent exact check of the three certificates."""
import sys, json, random, itertools
sys.path.insert(0, '/home/claude/referee')
from lib import *

rng = random.Random(20261128)
out = {}
N10 = [norm(x) for x in load('data/neighbourly_10.json')]
claimed = {'sphere73_deg8_X4': (8, 4, 5, 4, 8), 'sphere943_deg8_X4': (8, 4, 7, 4, 8), 'sphere74_deg8_X3': (8, 3, 5, 3, 8)}
for name, idx in [('sphere73_deg8_X4', 73), ('sphere943_deg8_X4', 943), ('sphere74_deg8_X3', 74)]:
    d = load('certificates/%s.json' % name)
    res = {}
    F = norm(d['facets'])
    res['facets_given_sorted'] = (F == [tuple(x) for x in d['facets']])
    res['same_facet_set_as_neighbourly_10[idx]'] = (F == N10[idx])
    V = d['V']; C = d['C']
    res['fvector'] = fvector(F)
    res['neighbourly'] = fvector(F)[1] == V * (V - 1) // 2
    res['closed_pm_sphere_links_chi0'] = is_closed_pm_with_sphere_links(F, V)
    sh = find_shelling(F, rng=random.Random(1))
    res['shelling_found'] = sh is not None
    res['shelling_verified_from_definition'] = verify_shelling(sh)
    res['shelling'] = sh
    res['homology_H0..H3 (betti, torsion)'] = homology(F)
    o = orient(F)
    eps = d['eps']
    res['orientation_matches_eps'] = (o == eps) if F == [tuple(x) for x in d['facets']] else 'facet order differs'
    res['orientation_matches_minus_eps'] = (o == [-e for e in eps])
    # minors
    mins = [det4(*[C[x] for x in S]) for S in itertools.combinations(range(V), 4)]
    mins2 = [detn([C[x] for x in S]) for S in itertools.combinations(range(V), 4)]
    res['n_minors'] = len(mins); res['minors_zero'] = sum(1 for m in mins if m == 0)
    res['det4_equals_cofactor_det'] = mins == mins2
    res['min_abs_minor'] = min(abs(m) for m in mins)
    res['integer_entries'] = all(isinstance(x, int) for r in C for x in r)
    res['facet_signs s_G (+,-)'] = (sum(1 for G, oG in zip(F, o) if oG * sgn(det4(*[C[g] for g in G])) > 0),
                                   sum(1 for G, oG in zip(F, o) if oG * sgn(det4(*[C[g] for g in G])) < 0))
    # n_k at many u
    vals = {}
    ngen = 0
    for t in range(2000):
        if t < 1000:
            u = rand_u(rng)
        elif t < 1500:
            u = rand_u(rng, -5, 5)
        else:  # near +-C_v
            v = rng.randrange(V); s = rng.choice([1, -1]); w = rand_u(rng, -9, 9)
            u = [s * 10 ** 6 * C[v][i] + w[i] for i in range(4)]
        # generic w.r.t. ALL triples of vectors, as CLAIMS.md requires
        if any(det4(u, C[a], C[b], C[c]) == 0 for a, b, c in itertools.combinations(range(V), 3)):
            continue
        r = nk(F, o, C, u)
        ngen += 1
        vals[r] = vals.get(r, 0) + 1
    res['generic_u_tested'] = ngen
    res['nk_values_seen'] = {str(k): v for k, v in vals.items()}
    (n,) = vals.keys() if len(vals) == 1 else (None,)
    res['nk'] = n
    res['nk_claimed'] = claimed[name]
    res['nk_equals_claim_up_to_global_sign'] = n is not None and (n == claimed[name] or tuple(-x for x in n) == claimed[name])
    if n:
        res['deg'] = n[0]; res['X'] = n[1]; res['W=4deg+X'] = 4 * n[0] + n[1]; res['F'] = len(F)
        res['sum_nk'] = sum(n)
        res['sum_sG'] = sum(oG * sgn(det4(*[C[g] for g in G])) for G, oG in zip(F, o))
    if 'nk' in d:
        res['nk_in_file'] = d['nk']
    out[name] = res
    for k, v in res.items():
        if k != 'shelling':
            print(name, k, v)
    print()
json.dump(out, open('/home/claude/referee/out_A_certificates.json', 'w'), indent=1, default=str)
