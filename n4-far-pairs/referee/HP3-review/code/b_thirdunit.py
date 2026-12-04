# b_thirdunit.py -- Part B (third unit for two far adjacent pairs), referee encoder refenc.py.
# Demand everywhere: (R) on every 5-set, all 8 pair-block orderings >= K (fan side +1), GP on a stated family.
# usage: python b_thirdunit.py <part>   part in B1 B2 B3 B4 B5 B6 B7
import sys, os, itertools, json, time, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import refenc as rf
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'logs')
part = sys.argv[1]
LOG = open(os.path.join(OUT, f'{part}.log'), 'a')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
SOLV = ('cadical195', 'glucose4', 'minisat22')

def orders_of(U): return rf.block_orderings([(U[0], U[1]), (U[2], U[3])])
def base(V, U, K, radon=True):
    """encoder with (R) everywhere and the 8 block-ordering demands >= K (seqcounter); returns E"""
    E = rf.Ref(V)
    if radon:
        for Q in itertools.combinations(range(V), 5): E.add_R(Q)
    if K is not None:
        for o in orders_of(U):
            terms = [(o[i], o[:i], j) for i in range(4) for j in rf.fan_slots(V, o[i])]
            L, n = E.count_lits(terms)
            cnf = CardEnc.atleast(lits=L, bound=K + n, top_id=E.nv, encoding=EncType.seqcounter); E.nv = max(E.nv, cnf.nv); E.cl += cnf.clauses
    return E
def decide(V, U, K, sixes=(), rels=(), solvers=('cadical195',), radon=True):
    E = base(V, U, K, radon)
    for six in sixes: E.add_GP6(six)
    for six, pr in rels: E.add(E.GP_clauses(six, pr))
    res = {}; chi = None
    for name in solvers:
        with Solver(name=name, bootstrap_with=E.cl) as s:
            r = s.solve(); res[name] = 'SAT' if r else 'UNSAT'
            if r and chi is None: chi = rf.chi_from_model(V, s.get_model())
    assert len(set(res.values())) == 1, res
    ev = None
    if chi is not None: ev = sorted(rf.ev_order(chi, V, o) for o in orders_of(U))
    return res, ev, chi
def allsix(V): return list(itertools.combinations(range(V), 6))

if part == 'B1':
    for U in ((0, 1, 5, 6), (0, 1, 6, 7)):
        for K in (11, 12):
            res, ev, chi = decide(13, U, K, sixes=allsix(13), solvers=SOLV)
            extra = ''
            if chi: extra = f'8 block sums evaluated {ev}; all 24 orderings {sorted({rf.ev_order(chi,13,o) for o in itertools.permutations(U)})}; (R),GP violations {rf.violations(chi, range(13))}'
            P(f'B1 V=13 U={U} all GP, K={K}:', res, extra)

if part == 'B2':
    for U in ((0, 1, 5, 6), (0, 1, 6, 7)):
        for v in range(13):
            if v in U: continue
            fam = [s for s in allsix(13) if v not in s]
            res, ev, chi = decide(13, U, 12, sixes=fam, solvers=('cadical195', 'glucose4'))
            extra = ''
            if chi:
                bad_in = sum(1 for six in fam for pr in itertools.combinations(six, 2) if not rf.ev_GP(chi, six, pr))
                nR = sum(1 for Q in itertools.combinations(range(13), 5) if not rf.ev_R(chi, Q))
                extra = f'block sums {ev}; GP violations inside the family {bad_in}; (R) violations {nR}'
            P(f'B2 V=13 U={U} drop GP through v={v} ({len(fam)} six-sets), K=12:', res, extra)

if part == 'B4':
    for V, U, K in ((13, (0, 1, 5, 6), 12), (13, (0, 1, 6, 7), 12), (15, (0, 1, 6, 7), 16), (15, (0, 1, 7, 8), 16)):
        Us = set(U); P1 = {U[0], U[1]}; P2 = {U[2], U[3]}
        fams = {'contains U': lambda s: Us <= s, '>=3 of U': lambda s: len(s & Us) >= 3, 'contains a whole pair': lambda s: P1 <= s or P2 <= s,
                'exactly 3 of U': lambda s: len(s & Us) == 3}
        for name, pred in fams.items():
            fam = [s for s in allsix(V) if pred(set(s))]; t = time.time()
            res, ev, chi = decide(V, U, K, sixes=fam, solvers=('cadical195', 'glucose4'))
            P(f'B4 V={V} U={U} K={K} family "{name}" ({len(fam)} six-sets):', res, f'block sums {ev}' if ev else '', f'[{time.time()-t:.0f}s]')

if part == 'B6':
    for V, U, law in ((11, (0, 1, 5, 6), 10), (13, (0, 1, 5, 6), 14), (13, (0, 1, 6, 7), 14), (15, (0, 1, 6, 7), 18), (15, (0, 1, 7, 8), 18), (17, (0, 1, 8, 9), 22)):
        Pp = (U[0], U[1]); Qp = (U[2], U[3])
        rels = [(tuple(sorted(sg + r)), sg) for sg in (Pp, Qp) for r in itertools.combinations([t for t in range(V) if t not in sg], 4)]
        res, ev, chi = decide(V, U, law - 1, rels=rels, solvers=('cadical195', 'glucose4'))
        bad = sum(1 for six, sg in rels if not rf.ev_GP(chi, six, sg)) if chi else None
        P(f'B6 V={V} U={U}: (R) + {len(rels)} contraction relations (s = P or Q), K = law-1 = {law-1}:', res, f'block sums {ev}; violated contraction relations {bad}')
        res2, ev2, _ = decide(V, U, law, rels=(), solvers=('cadical195', 'glucose4'))
        P(f'       (R) only, K = law = {law}:', res2, '  -> (R) alone gives exactly law-1' if res2['cadical195'] == 'UNSAT' else '')
        res3, ev3, _ = decide(V, U, law, rels=(), solvers=('cadical195',), radon=False)
        P(f'       no (R), no GP (free sign patterns), K = law = {law}:', res3)

def four_state_terms(V, U):
    y, x, z, w = U; out = []
    for blk, other in (((y, x), (z, w)), ((z, w), (y, x))):
        for u in blk:
            p = [v for v in blk if v != u][0]
            for N in ((), (p,), tuple(sorted(other)), tuple(sorted((p,) + other))):
                for j in rf.fan_slots(V, u): out.append((u, N, j))
    return out
def classify(V, U, u, j):
    """Theorem C1's slot kinds for the fan of u: 'cross' (contains a point of the other pair: j = c-1, c, d),
       'end' (the two free-end triples of u's pair: slots a+2, a+3, a-3 of a; a+3, a-3, a-2 of a+1), else 'mid'"""
    y, x, z, w = U; a, c, d = (y, z, w) if u in (y, x) else (z, y, x)
    if j in ((c - 1) % V, c, d): return 'cross'
    if u == a: return 'end' if j in ((a + 2) % V, (a + 3) % V, (a - 3) % V) else 'mid'
    return 'end' if j in ((a + 3) % V, (a - 3) % V, (a - 2) % V) else 'mid'

if part == 'B3':
    V = 13
    for U in ((0, 1, 5, 6), (0, 1, 6, 7)):
        y, x, z, w = U
        # slot census and budget of Theorem C1
        cnt = collections.Counter((('P' if u in (y, x) else 'Q'), classify(V, U, u, j)) for u in U for j in rf.fan_slots(V, u))
        P(f'B3 V=13 U={U}: d = z-x = {z-x}, d\' = V-2-d = {V-2-(z-x)}; slots per pair by kind:', dict(cnt))
        for pair in ('P', 'Q'):
            bud = cnt[(pair, 'cross')] * 1 + cnt[(pair, 'mid')] * 2 + (cnt[(pair, 'end')] * 2 - 4)
            P(f'    budget {pair}: {cnt[(pair,"cross")]} cross x 1 + {cnt[(pair,"mid")]} middle x 2 + ({cnt[(pair,"end")]} end x 2 - 2 per triple x 2) = {bud}  (4V-26 = {4*V-26})')
        # check for wrap/overlap problems: every cross slot really contains z or w, no end slot does
        for u in U:
            oth = (z, w) if u in (y, x) else (y, x)
            for j in rf.fan_slots(V, u):
                k = classify(V, U, u, j); touches = (j in oth) or ((j + 1) % V in oth)
                assert (k == 'cross') == touches, (u, j, k)
        # pattern maxima of N_P, N_Q (free sign patterns): 26 SAT, 27 UNSAT
        for pair, blk in (('P', (y, x)), ('Q', (z, w))):
            T = [t for t in four_state_terms(V, U) if t[0] in blk]; r = {}
            for K in (26, 27):
                E = rf.Ref(V); L, n = E.count_lits(T); cnf = CardEnc.atleast(lits=L, bound=K + n, top_id=E.nv, encoding=EncType.seqcounter)
                for name in ('cadical195', 'glucose4'):
                    with Solver(name=name, bootstrap_with=E.cl + cnf.clauses) as s: r[(K, name)] = 'SAT' if s.solve() else 'UNSAT'
            P(f'    free sign patterns, N_{pair} >= 26 / >= 27:', r)
        # extremal chirotopes: all GP + (R), one ordering (sorted U) >= 11, random bracket assumptions
        E = rf.Ref(V)
        for Q in itertools.combinations(range(V), 5): E.add_R(Q)
        for six in allsix(V): E.add_GP6(six)
        o = U; terms = [(o[i], o[:i], j) for i in range(4) for j in rf.fan_slots(V, o[i])]
        L, n = E.count_lits(terms); cnf = CardEnc.atleast(lits=L, bound=11 + n, top_id=E.nv, encoding=EncType.seqcounter)
        S = Solver(name='cadical195', bootstrap_with=E.cl + cnf.clauses); rnd = random.Random(2026); models = []; tries = 0
        br = list(range(1, E.nbr + 1))
        while len(models) < 40 and tries < 600:
            tries += 1
            if S.solve(assumptions=[b if rnd.random() < .5 else -b for b in rnd.sample(br, 8)]): models.append(rf.chi_from_model(V, S.get_model()))
        FT = four_state_terms(V, U); agg = collections.Counter(); Sv = collections.Counter(); Nv = collections.Counter(); allord = collections.Counter(); viol = collections.Counter()
        for chi in models:
            g = collections.Counter()
            for (u, N, j) in FT: g[(u, j)] += rf.ev_slot(chi, V, u, N, j)
            dc = sum(1 - v for (u, j), v in g.items() if classify(V, U, u, j) == 'cross')
            dm = sum(2 - v for (u, j), v in g.items() if classify(V, U, u, j) == 'mid')
            de = 16 - sum(v for (u, j), v in g.items() if classify(V, U, u, j) == 'end')
            agg[(dc, dm, de)] += 1; Nv[sum(g.values())] += 1; Sv[rf.ev_order(chi, V, U)] += 1
            allord[tuple(sorted({rf.ev_order(chi, V, oo) for oo in itertools.permutations(U)}))] += 1
        viol = rf.violations(models[0], range(V))
        P(f'    {len(models)} models in {tries} tries: S(sorted ordering) {dict(Sv)}; all-24-orderings value sets {dict(allord)}; N {dict(Nv)}; first model (R),GP violations {viol}')
        P(f'    (cross, middle, end-triple) deficits -> models: {dict(agg)}')
        S.delete()

def core_run(V, U, K, cands, kind, seeds, solver='glucose4'):
    """deletion-based minimal subfamily of cands (six-sets or relations) keeping 'all 8 block orderings >= K' UNSAT"""
    E = base(V, U, K); sel = {}
    for c in cands:
        v = E.new(); sel[c] = v
        if kind == 'six': E.add_GP6(c, sel=v)
        else: E.add(E.GP_clauses(*c), sel=v)
    S = Solver(name=solver, bootstrap_with=E.cl); inv = {v: k for k, v in sel.items()}; out = []
    assert not S.solve(assumptions=list(sel.values()))
    for seed in seeds:
        t = time.time(); rnd = random.Random(seed); S.solve(assumptions=list(sel.values())); keep = [inv[l] for l in S.get_core()]; rnd.shuffle(keep)
        for k in list(keep):
            if k not in keep: continue
            tr = [q for q in keep if q != k]
            if not S.solve(assumptions=[sel[q] for q in tr]):
                c2 = {inv[l] for l in S.get_core()}; keep = [q for q in tr if q in c2]
        # second pass: true deletion-minimality check (every single removal makes it SAT)
        minimal = all(S.solve(assumptions=[sel[q] for q in keep if q != k]) for k in keep)
        out.append(keep); P(f'    seed {seed}: {len(keep)} {"six-sets" if kind=="six" else "relations"}; deletion-minimal verified: {minimal}; points {sorted({p for c in keep for p in (c if kind=="six" else c[0])})} [{time.time()-t:.0f}s]')
    S.delete(); return out

if part == 'B5':
    res = {}
    for V, U, K, seeds in ((13, (0, 1, 6, 7), 12, (0, 1)), (13, (0, 1, 5, 6), 12, (0,)), (15, (0, 1, 7, 8), 16, (0,))):
        Us = set(U); fam = [s for s in allsix(V) if len(set(s) & Us) >= 3]
        P(f'B5 V={V} U={U} K={K}: minimal six-set families inside ">=3 of U" ({len(fam)} six-sets)')
        cores = core_run(V, U, K, fam, 'six', seeds); res[str((V, U))] = cores
        for keep in cores:
            P('    six-sets by number of points of U:', dict(collections.Counter(len(set(s) & Us) for s in keep)))
            # re-check the found family from scratch with two other solvers
            r, _, _ = decide(V, U, K, sixes=keep, solvers=('cadical195', 'minisat22')); P('    family re-checked from scratch:', r)
    json.dump(res, open(os.path.join(OUT, 'B5_minfam.json'), 'w'))

if part == 'B7':
    res = {}
    for V, U, K, seeds in ((13, (0, 1, 6, 7), 12, (0, 1)), (13, (0, 1, 5, 6), 12, (0,))):
        Us = set(U); Pp = {U[0], U[1]}; Qp = {U[2], U[3]}
        rels = [(six, sg) for six in allsix(V) if len(set(six) & Us) >= 3 for sg in itertools.combinations(six, 2)]
        P(f'B7 V={V} U={U} K={K}: relation-level cores inside ">=3 of U" ({len(rels)} relations)')
        cores = core_run(V, U, K, rels, 'rel', seeds); res[str((V, U))] = cores
        def kind(sg):
            s = set(sg); return 'PP' if s == Pp else 'QQ' if s == Qp else 'P+Q' if s & Pp and s & Qp else 'P+f' if s & Pp else 'Q+f' if s & Qp else 'ff'
        for keep in cores:
            P('    pairs s by kind:', dict(collections.Counter(kind(sg) for six, sg in keep)))
            r, _, _ = decide(V, U, K, rels=keep, solvers=('cadical195', 'minisat22')); P('    core re-checked from scratch:', r)
    json.dump(res, open(os.path.join(OUT, 'B7_relcore.json'), 'w'))
