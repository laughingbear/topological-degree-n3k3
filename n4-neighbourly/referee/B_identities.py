"""Claim S: exact tests of S1, S2, S3 and of the facts they rest on (n_k independent of u, n_0=n_4, n_1=n_3),
plus the link bound |w_v| <= floor((3 d_v - 8)/4), on random integer maps on many spheres."""
import sys, json, random, itertools
sys.path.insert(0, '/home/claude/referee')
from lib import *

rng = random.Random(777)
S = load('data/spheres.json')
tests = []   # (label, V, facets)
# spheres of different sizes, neighbourly and not
for V, idxs in [(5, [0]), (6, [0, 1]), (7, [0, 1, 2, 3, 4]), (8, [0, 5, 11, 17, 23, 30, 38]), (9, [0, 100, 333, 700, 1000, 1295])]:
    for i in idxs:
        tests.append(('spheres.json V=%d #%d' % (V, i), V, norm(S[str(V)][i])))
for V in (8, 9):
    L = load('data/neighbourly_%d.json' % V)
    for i in ([0, 3] if V == 8 else [0, 17, 49]):
        tests.append(('neighbourly_%d #%d' % (V, i), V, norm(L[i])))
N10 = load('data/neighbourly_10.json')
for i in (0, 73, 74, 943, 2000, 3539):
    tests.append(('neighbourly_10 #%d' % i, 10, norm(N10[i])))
tests.append(('sphere_deg9 (V=10,E=40)', 10, norm(load('data/sphere_deg9.json')['facets'])))
R = load('data/record_spheres_V12_V14.json')
tests.append(('record V12', 12, norm(R['V12_deg13_facets'])))
tests.append(('record V14', 14, norm(R['V14_deg17_facets'])))

# special maps: the three certificates
special = {}
for name, idx in [('sphere73_deg8_X4', 73), ('sphere943_deg8_X4', 943), ('sphere74_deg8_X3', 74)]:
    special['neighbourly_10 #%d' % idx] = load('certificates/%s.json' % name)['C']

# high-degree maps from the authors' public repository (their data; used here only as inputs with large |deg|)
REPO = '/home/claude/n3repo/'
m = json.load(open(REPO + 'n4-bounds/data/examples/v10/vertexmap_deg9_nonpolytopal.json'))
special['sphere_deg9 (V=10,E=40)'] = [[m['C'][i][v] for i in range(4)] for v in range(10)]
special['record V12'] = json.load(open(REPO + 'n4-records/certs/V12_deg13.json'))['C_int']
special['record V14'] = json.load(open(REPO + 'n4-records/certs/V14_deg17.json'))['C_int']
for f in ('polytope_N10_deg8', 'polytope_N12_deg11', 'polytope_N14_deg16'):
    d = load('data/%s.json' % f)
    A = d['A']; n_ = len(A); Fh = []
    for S_ in itertools.combinations(range(n_), 4):
        sg = {sgn(det4(*([[A[S_[i]][j] - A[S_[0]][j] for j in range(4)] for i in range(1, 4)] + [[A[x][j] - A[S_[0]][j] for j in range(4)]]))) for x in range(n_) if x not in S_}
        if len(sg) == 1 and 0 not in sg:
            Fh.append(S_)
    tests.append((f + ' boundary', n_, norm(Fh)))
    special[f + ' boundary'] = [[d['C'][i][v] for i in range(4)] for v in range(n_)]

rows = []
fails = []
tot_maps = 0; tot_vertex_checks = 0; both_signs = 0; maxdeg_seen = 0; link_tight = 0
wstats = {}
for label, V, F in tests:
    o = orient(F)
    assert o is not None
    fv = fvector(F)
    degs = []
    nmaps = 14 if V <= 10 else 5
    for t in range(nmaps):
        if t == 0 and label in special:
            C = special[label]
        elif t % 3 == 1:
            C = rand_map(V, rng, -6, 6)
        elif t % 3 == 2:
            # vectors clustered near few directions: gives facets of both signs and larger |deg| more often
            base = [[rng.randint(-9, 9) for _ in range(4)] for _ in range(3)]
            while True:
                C = [[rng.choice([1, -1]) * 20 * b[i] + rng.randint(-25, 25) for i in range(4)] for b in (rng.choice(base) for _ in range(V))]
                if all_minors_nonzero(C):
                    break
        else:
            C = rand_map(V, rng)
        tot_maps += 1
        sG = [oG * sgn(det4(*[C[g] for g in G])) for G, oG in zip(F, o)]
        if 1 in sG and -1 in sG:
            both_signs += 1
        # n_k at several generic u
        seen = set()
        for _ in range(12):
            u = rand_u(rng)
            if any(det4(u, C[a], C[b], C[c]) == 0 for a, b, c in itertools.combinations(range(V), 3)):
                continue
            seen.add(nk(F, o, C, u))
        if len(seen) != 1:
            fails.append((label, t, 'n_k depends on u', list(seen))); continue
        n = seen.pop()
        if n[0] != n[4] or n[1] != n[3]:
            fails.append((label, t, 'symmetry', n))
        deg, X = n[0], n[1]
        degs.append(deg); maxdeg_seen = max(maxdeg_seen, abs(deg))
        sumw = 0
        for v in range(V):
            M = Mk(F, o, C, v)
            dv = sum(1 for e in itertools.combinations(range(V), 2) if v in e and any(set(e) <= set(G) for G in F))
            # link degree from the definition, at several directions w; must be independent of w and n_0 = n_3
            ls = set()
            for _ in range(4):
                w = rand_u(rng)
                r = link_nk(F, o, C, v, w)
                if r is not None:
                    ls.add(r)
            if len(ls) != 1:
                fails.append((label, t, v, 'link n_k depends on w', list(ls))); continue
            ln = ls.pop()
            if ln[0] != ln[3] or ln[1] != ln[2]:
                fails.append((label, t, v, 'link symmetry', ln))
            wv = ln[0]
            sumw += wv
            # independent 3-dim computation: project along C_v with an explicit integer quotient map, own 2-d orientation
            cv = C[v]
            p = max(range(4), key=lambda i: abs(cv[i]))
            proj = lambda x: [x[i] * cv[p] - cv[i] * x[p] for i in range(4) if i != p]
            L = sorted(link(F, v))
            Cb = {w_: proj(C[w_]) for w_ in range(V) if w_ != v}
            o2 = orient2(L)
            w3 = set()
            for _ in range(3):
                r = nk3(L, o2, Cb, [rng.randint(-999, 999) for _ in range(3)])
                if r is not None:
                    w3.add(r[0])
            if len(w3) != 1 or abs(w3.pop()) != abs(wv):
                fails.append((label, t, v, '3-dim link degree mismatch'))
            tot_vertex_checks += 1
            bound = (3 * dv - 8) // 4
            if M[4] != deg:
                fails.append((label, t, v, 'S1', M, deg))
            if M[0] != deg - wv:
                fails.append((label, t, v, 'S2', M, deg, wv))
            if M[3] != X - wv:
                fails.append((label, t, v, 'S3', M, X, wv))
            # companion identities (not claimed; from u -> +C_v with n_1 and n_2): M_1 = X - n_1(link), M_2 = n_2 - n_2(link)
            if M[1] != X - ln[1] or M[2] != n[2] - ln[2]:
                fails.append((label, t, v, 'companion M_1/M_2', M, n, ln))
            if abs(wv) > bound:
                fails.append((label, t, v, 'LINK BOUND VIOLATED', wv, dv, bound))
            if abs(wv) == bound:
                link_tight += 1
            wstats[(dv, abs(wv))] = wstats.get((dv, abs(wv)), 0) + 1
        # identity used (but not stated) in claim W1:  sum_v w_v = 4 deg + X = W
        if sumw != 4 * deg + X:
            fails.append((label, t, 'sum_v w_v != W', sumw, deg, X))
    rows.append((label, V, fv[1], fv[3], fv[1] == V * (V - 1) // 2, nmaps, sorted(set(degs))))
    print(rows[-1], flush=True)
print('spheres', len(tests), 'maps', tot_maps, 'maps with facets of both signs', both_signs, 'vertex checks', tot_vertex_checks)
print('max |deg| seen', maxdeg_seen, 'link bound attained', link_tight, 'FAILS', len(fails))
print('distribution (d_v,|w_v|):', sorted(wstats.items()))
for f in fails[:20]:
    print('FAIL', f)
json.dump({'rows': rows, 'maps': tot_maps, 'both_signs': both_signs, 'vertex_checks': tot_vertex_checks,
           'fails': fails, 'wstats': sorted((list(k), v) for k, v in wstats.items())},
          open('/home/claude/referee/out_B_identities.json', 'w'), indent=1, default=str)
