# r6_controls.py -- referee check R6: controls.  Each one shows that a check of R1/R2 CAN fail, or tests a hand remark of the report.
# Run: python3 -I r6_controls.py <dir of e3ref.py and r1_tables.py> <certificate_branch.json>
import sys, json, itertools, random, copy
sys.path.insert(0, sys.argv[1])
import e3ref as R, r1_tables as T1
cert = json.load(open(sys.argv[2])); ROWS = [('ym', 'y', 'x'), ('y', 'x', 'xp'), ('tm', 't', 'tp')]
# 1. the period check must reject a false bound: Lemma U's tables with "one short"
for arc in '12':
    for par in ('even', 'odd'):
        try: T1.period(T1.conv(cert['U'][arc]['tables']), par, 1); print('1. CONTROL FAILED'); sys.exit(1)
        except AssertionError as e: pass
print('1. period check rejects "ARC <= tgt - 1" for the unconditional tables (4 of 4): ok')
# 2. each case needs its cube: with the case's own state bits but no cube, the chain bound is tgt, not tgt - 1 (at the smallest n)
need = 0
for par in ('even', 'odd'):
    for i, case in enumerate(cert['cases'][par]):
        bits = [tuple(b) for b in case['bits']]; Tn, _ = T1.tables(17, 8, case['arc'], bits, [], 1); n0 = 2 if par == 'even' else 1
        v = Tn['L'] if n0 == 1 else T1.vm(Tn['L'], Tn['W']); need += (T1.dot(v, Tn['R']) == R.tgt(n0))
print('2. without its cube, the chain bound at the smallest n equals tgt(n) in', need, 'of 25 cases (the cube is what lowers it)')
# 3. the relations matter: Lemma U's chain without GP, and without (R)
orig_gp, orig_r = R.Enc.add_GP, R.Enc.add_R
for label, patch in (('without GP', ('add_GP',)), ('without (R)', ('add_R',)), ('without GP and (R)', ('add_GP', 'add_R'))):
    for nm in patch: setattr(R.Enc, nm, lambda self, *a: None)
    out = {}
    for arc in (1, 2):
        Tn, _ = T1.tables(17, 8, arc, ROWS, [], 1); v = Tn['L']; b = []
        for n in range(1, 9):
            if n > 1: v = T1.vm(v, Tn['W'])
            b.append(T1.dot(v, Tn['R']))
        out[arc] = b
        out['k0', arc] = [T1.period(Tn, par, 0)[0] for par in ('even', 'odd')]          # all lengths, both parities (raises if it fails)
    M = T1.LM(17, 8, (), R.split(17, 8)['FIX']); out['FIX'] = M.mx([]); M.close()
    R.Enc.add_GP, R.Enc.add_R = orig_gp, orig_r
    print('3.', label, ': chain bound of arc 1, arc 2 for n = 1..8:', out[1], out[2], '| max FIX', out['FIX'], '| period check passes for all n, k0 =', out['k0', 1], out['k0', 2], '| tgt:', [R.tgt(n) for n in range(1, 9)])
# 4. a planted error in the certificate is detected by the table comparison
bad = copy.deepcopy(cert); bad['U']['1']['tables']['W'][3][5] -= 1
Tn, _ = T1.tables(17, 9, 1, ROWS, [], 1); print('4. planted error (one W entry lowered by 1) detected:', Tn != T1.conv(bad['U']['1']['tables']), '| true table equal:', Tn == T1.conv(cert['U']['1']['tables']))
# 5. hand remark: S(-chi) = -S(chi) slot by slot, and the transfer family is invariant under chi -> -chi.  So the theorem bounds |S|.
rng = random.Random(5); mism = 0; tot = 0
def slotval(chi, V, t, u, j):
    N = R.TWIST(u, t); g, subs = R.facet_and_subs(V, u, j); br = lambda X: R.perm_sign(X) * chi[tuple(sorted(X))] * (-1 if len(set(X) & N) % 2 else 1)
    a = br(g); b = [br(h) for h in subs]; return 1 if (a == 1 and all(z == -1 for z in b)) else (-1 if (a == -1 and all(z == 1 for z in b)) else 0)
for _ in range(20):
    V = rng.choice([9, 11, 13]); t = rng.randrange(5, V - 3); chi = {S4: rng.choice((1, -1)) for S4 in itertools.combinations(range(V), 4)}; neg = {k: -v for k, v in chi.items()}
    for u in (0, 1, t):
        for j in R.fan_edges(V, u): tot += 1; mism += (slotval(chi, V, t, u, j) != -slotval(neg, V, t, u, j))
E, _ = R.full_instance(11, 6); cls = {frozenset(c) for c in E.cl[:0]}
Ef = R.Enc(11, 6)
for j in range(11): Ef.relations(set(R.F7(11, 6)) | {j, (j + 1) % 11})
A = {frozenset(c) for c in Ef.cl}; B = {frozenset(-l for l in c) for c in Ef.cl}
print('5. slot values under chi -> -chi: mismatches', mism, 'of', tot, '| relation clause set invariant under negating every bracket:', A == B)
# 6. ordering independence on REAL configurations only (sanity of the ordering convention; this is NOT a check of Lemma A1-OM)
def det_sign(rows):
    import fractions
    A = [[fractions.Fraction(v) for v in r] for r in rows]; d = 1
    for i in range(4):
        p = next(r for r in range(i, 4) if A[r][i] != 0)
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        if A[i][i] < 0: d = -d
        for r in range(i + 1, 4):
            f = A[r][i] / A[i][i]
            for c in range(i, 4): A[r][c] -= f * A[i][c]
    return d
def w_fan(chi, V, u, N):
    tot = 0
    for j in R.fan_edges(V, u):
        g, subs = R.facet_and_subs(V, u, j); br = lambda X: R.perm_sign(X) * chi[tuple(sorted(X))] * (-1 if len(set(X) & N) % 2 else 1)
        a = br(g); b = [br(h) for h in subs]; tot += 1 if (a == 1 and all(z == -1 for z in b)) else (-1 if (a == -1 and all(z == 1 for z in b)) else 0)
    return tot
diff = 0; n = 0; smax = -99
for _ in range(60):
    V = rng.choice([9, 11, 13]); t = rng.randrange(5, V - 3); pts = [[rng.randint(-10**6, 10**6) for _ in range(4)] for _ in range(V)]
    chi = {S4: det_sign([pts[i] for i in S4]) for S4 in itertools.combinations(range(V), 4)}
    sums = [sum(w_fan(chi, V, o[i], frozenset(o[:i])) for i in range(3)) for o in itertools.permutations((0, 1, t))]
    n += 1; diff += (len(set(sums)) != 1); smax = max(smax, abs(sums[0]) - (R.tgt(t - 4) + R.tgt(V - t - 3) + 1))
print('6. real vector configurations (no (R) imposed):', n, '| with ordering-dependent sum:', diff, '| max |S| - bound over them:', smax)
print('R6: CONTROLS DONE')
