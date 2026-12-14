"""Item 5 (OWN): the 5-set rule.
(a) own 5-set tables (sector method) on random 5-sets: always 10 patterns; every table pattern is realised by an explicit exact h
    (constructed from the kernel basis); random heights never leave the table.
(b) the 3-element form (BSY Lemma 2.6(2)): pattern p allowed iff its restriction to every 3 of the 5 circuits is realisable for
    those 3 (6 of 8) - compared with the 10-pattern table.
(c) 5-set rule => edge rule on 6-point configurations: all OM liftings (sign vectors on the 15 circuits obeying the 6 five-set
    tables) enumerated by DFS; the edge rule checked on the cell; each lifting tested EXACTLY for being a height pattern.
(d) Phi_OM with an own extended formulation on three k = 4 gap paths (P408 #0: OM = edge; #16 and #44: OM = true per P414), own
    Phi_edge, and exact Phi_true; then a try at k = 5 (Theorem C, P408 k5 #0) which P414 could not reach.
usage: python3 item5_om.py RUN_DIR LOG [part]"""
import sys, os, json, random, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
from realise17 import realisable, cramer, null_space_exact, phi_true_exact
from om17 import coords5, patterns_from_coords, table5, all_tables, check_om, om_milp
from milp17 import max_min_linear
RUN = sys.argv[1]; out = open(sys.argv[2], 'w'); PART = sys.argv[3] if len(sys.argv) > 3 else 'abcd'
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
rng = random.Random(5150)

def pats_m(cs):
    """realisable sign patterns of m vectors in R^2 (sector probing), m >= 2"""
    m = len(cs); pats = set()
    for x in range(m):
        a, b = cs[x]; perp = (-b, a); lim = None
        for y in range(m):
            if y == x: continue
            num = abs(cs[y][0] * perp[0] + cs[y][1] * perp[1]); den = abs(cs[y][0] * a + cs[y][1] * b)
            if den != 0:
                q = num / den; lim = q if lim is None or q < lim else lim
        delta = (lim / 2) if lim is not None else Fr(1)
        for s1 in (1, -1):
            for s2 in (1, -1):
                u = (s1 * perp[0] + s2 * delta * a, s1 * perp[1] + s2 * delta * b)
                pats.add(tuple(1 if cs[y][0] * u[0] + cs[y][1] * u[1] > 0 else -1 for y in range(m)))
    return pats

if 'a' in PART or 'b' in PART:
    nset = 200; bad_rand = bad_exact = bad_3 = 0; sizes = set(); s3 = set()
    for t in range(nset):
        G = random_G(5, rng); T = (0, 1, 2, 3, 4)
        cs = coords5(G, T); tab = patterns_from_coords(cs); sizes.add(len(tab))
        # exact realisation of every pattern: h = w1 k1 + w2 k2 with (k_i . h) = u_i
        M = [[G[c][r] for c in range(5)] for r in range(3)]; k1, k2 = null_space_exact(M)
        circs = [tuple(T[q] for q in range(5) if q != x) for x in range(5)]
        g11 = sum(a * a for a in k1); g12 = sum(a * b for a, b in zip(k1, k2)); g22 = sum(b * b for b in k2)
        for p in tab:
            # find u for p by probing again (the pattern's own u), then h
            found = None
            for x in range(5):
                a, b = cs[x]; perp = (-b, a)
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        for dl in (Fr(1, 10 ** e) for e in range(1, 12)):
                            u = (s1 * perp[0] + s2 * dl * a, s1 * perp[1] + s2 * dl * b)
                            if tuple(1 if cs[y][0] * u[0] + cs[y][1] * u[1] > 0 else -1 for y in range(5)) == p: found = u; break
                        if found: break
                    if found: break
                if found: break
            det = g11 * g22 - g12 * g12; w1 = (found[0] * g22 - found[1] * g12) / det; w2 = (g11 * found[1] - g12 * found[0]) / det
            h = [w1 * a + w2 * b for a, b in zip(k1, k2)]
            sig = tuple(sgn(sum(c * h[T.index(l)] for c, l in zip(cramer(G, Q), Q))) for Q in circs)
            if sig != p: bad_exact += 1
        # random heights
        for r in range(300):
            h = [Fr(rng.randint(-10 ** 6, 10 ** 6), 10 ** 6) for _ in range(5)]
            sig = tuple(sgn(sum(c * h[T.index(l)] for c, l in zip(cramer(G, Q), Q))) for Q in circs)
            if 0 in sig: continue
            if sig not in tab: bad_rand += 1
        # 3-element form
        three = set()
        for p in itertools.product((1, -1), repeat=5):
            ok = all(tuple(p[i] for i in A) in pats_m([cs[i] for i in A]) for A in itertools.combinations(range(5), 3))
            if ok: three.add(p)
        for A in itertools.combinations(range(5), 3): s3.add(len(pats_m([cs[i] for i in A])))
        if three != tab: bad_3 += 1
    P('(a) %d random 5-sets: table sizes %s; table patterns NOT reproduced by their exact h: %d; random heights (300 per set) outside the table: %d'
      % (nset, sizes, bad_exact, bad_rand))
    P('(b) 3-element form: triples always have %s realisable patterns; 3-element form != 10-pattern table on %d of %d sets' % (s3, bad_3, nset))

if 'c' in PART:
    def liftings(G):
        tabs = all_tables(G); circ = list(itertools.combinations(range(6), 4)); res = []
        order = circ; tl = list(tabs.items())
        def ok_partial(s):
            for T, (cs_, pats) in tl:
                if all(Q in s for Q in cs_) and tuple(s[Q] for Q in cs_) not in pats: return False
            return True
        def dfs(i, s):
            if i == len(order): res.append(dict(s)); return
            for v in (1, -1):
                s[order[i]] = v
                if ok_partial(s): dfs(i + 1, s)
                del s[order[i]]
        dfs(0, {}); return res
    ncfg = 0; tot_l = tot_h = viol = 0; per = []
    t0 = time.time()
    while ncfg < 40:
        G = random_G(6, rng); chi = Chi.from_G(G); pos = chi.positive()
        cyc = cell_cycle(chi, tuple(range(6)), pos)
        L = liftings(G); nh = 0
        for s in L:
            eta = {S: (1 if cramer(G, S)[0] > 0 else -1) * s[S] for S in pos}
            if cyc and changes([eta[S] for S in cyc]) > 2: viol += 1
            st, w = realisable(G, s, {Q: cramer(G, Q) for Q in s}); assert st in ('yes', 'no'); nh += (st == 'yes')
        ncfg += 1; tot_l += len(L); tot_h += nh; per.append((len(cyc), len(L), nh))
    P('(c) 40 random 6-vector configurations: %d OM liftings in total (all 5-set tables), %d of them height patterns (exact LP/Gordan); edge-rule violations among all OM liftings: %d; (cell length, #OM liftings, #height liftings) per configuration: %s; %.0f s'
      % (tot_l, tot_h, viol, per, time.time() - t0))

if 'd' in PART:
    om_ref = {r['name']: r for r in json.load(open(os.path.join(RUN, 'p414/out/om414_p408k4.json')))}
    paths = load_list(os.path.join(RUN, 'p408/out/samples408_k4.json'))
    for n in (0, 16, 44):
        G = parse_g(paths[n]['g']); N = len(G); chi = Chi.from_G(G); pos = chi.positive(); H, _ = crossing(chi)
        cells = list(all_cells(chi).values())
        t0 = time.time(); tabs = all_tables(G)
        obj = {S: H[S] * (1 if cramer(G, S)[0] > 0 else -1) for S in H}          # iota * eta = iota * sg * sigma
        v, sig, st, db = om_milp(N, tabs, objective=obj, tlim=900)
        eta = {S: (1 if cramer(G, S)[0] > 0 else -1) * sig[S] for S in pos}
        ve, eeta, ste, dbe = max_min_linear(sorted(pos), cells, [], objective=H, tlim=600)
        vt, pat, h = phi_true_exact(G, H)
        r = om_ref['p408_k4_#%d' % n]
        P('(d) P408 k4 #%d: U %d | own Phi_OM %s (status %d, dual bound %s; witness: tables violated %d, edge-rule max changes %d, X %d) | own Phi_edge %s | exact Phi_true %s | P414: OM %s edge %s true %s | %.0f s'
          % (n, len(H), round(v), st, db, check_om(tabs, sig), max(changes([eta[S] for S in c]) for c in cells), sum(H[S] * eta[S] for S in H),
             round(ve), vt, r['phi_om'], r['phi_edge'], r['phi_true'], time.time() - t0))
    for nm, G in (('Theorem C k = 5', thmC_G(5)), ('P408 k5 #0', parse_g(load_list(os.path.join(RUN, 'p408/out/samples408_k5.json'))[0]['g']))):
        N = len(G); chi = Chi.from_G(G); pos = chi.positive(); H, _ = crossing(chi); t0 = time.time(); tabs = all_tables(G)
        obj = {S: H[S] * (1 if cramer(G, S)[0] > 0 else -1) for S in H}
        v, sig, st, db = om_milp(N, tabs, objective=obj, tlim=900)
        if sig is None: P('(d) %s: no incumbent (status %d)' % (nm, st)); continue
        cells = list(all_cells(chi).values()); eta = {S: (1 if cramer(G, S)[0] > 0 else -1) * sig[S] for S in pos}
        P('(d) %s (k = 5, N %d, U %d): own Phi_OM %s (status %d, dual bound %s); witness tables violated %d, edge-rule max changes %d | %.0f s'
          % (nm, N, len(H), round(v), st, db, check_om(tabs, sig), max(changes([eta[S] for S in c]) for c in cells), time.time() - t0))
