# r3 -- (a) cover re-derived with the own encoder (item 4): 8-point model, FIX >= 3, the 22 cubes blocked -> UNSAT (minisat22 and z3);
#       every case needed; enumeration of ALL phi with FIX >= 3 (if few enough) and a plain-Python containment test;
#       control: what the cover needs (relations inside F8).
#  (b) z3 backend (pseudo-boolean, no counter): Lemma F, and the direct statement for all cases at V = 11, 13, 15.
#  (c) soundness fuzz of chain4 (the reviewed chain) against exact real maxima from the own encoder: random cubes / bits / hypothesis levels,
#       chain bound at n = 3, 5, 7 must be >= exact max ARC at V = 11, 13, 15.
# Usage: python3 r3_cover_fuzz_z3.py PKGCODE cover.json out.json
import sys, json, time, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref import *
import z3
sys.path.insert(0, sys.argv[1]); import chain4 as C
cov = json.load(open(sys.argv[2])); out = sys.argv[3]
cases = [[(tuple(f), s) for f, s in c['cube']] for c in cov['cases']]; RES = {}; t0 = time.time()
def dump(): json.dump(RES, open(out, 'w'), indent=1)
# ---------- (a)
def eight(V=11):
    R = Ref(V); R.relations(R.F8); FS = R.fix_slots(); ge = R.weight_counter(FS); return R, FS, ge
R, FS, ge = eight(); assert len(R.x) == 70
S = Solver(name='minisat22', bootstrap_with=R.cl)
fmax = solve_max(R, S, ge, [], 14, -14); sv = R.evaluate(S.get_model()); assert sum(sv[s] for s in FS) == fmax
blocks = [[-l for l in R.cube(c)] for c in cases]
def covered(idx):
    with Solver(name='minisat22', bootstrap_with=R.cl + [blocks[i] for i in idx]) as S2: return not S2.solve(assumptions=ge(3))
allc = list(range(len(cases)))
RES['cover'] = dict(F_max=fmax, covered=covered(allc), each_needed=all(not covered([k for k in allc if k != i]) for i in allc))
# enumeration of all phi (70 brackets) with FIX >= 3
xs = sorted(R.x.values()); cnt = 0; unc = 0; lim = 400000; tE = time.time(); hist = {}
with Solver(name='minisat22', bootstrap_with=R.cl) as S3:
    a3 = ge(3)
    while cnt < lim and S3.solve(assumptions=a3):
        mdl = S3.get_model(); val = set(mdl); phi = [x if x in val else -x for x in xs]; cnt += 1
        hits = [i for i, c in enumerate(cases) if all(l in val for l in R.cube(c))]
        if not hits: unc += 1
        hist[len(hits)] = hist.get(len(hits), 0) + 1
        S3.add_clause([-l for l in phi])
    complete = cnt < lim
RES['cover'].update(enumerated_phi=cnt, enumeration_complete=complete, uncovered_in_enumeration=unc, hits_histogram=hist, enum_sec=round(time.time() - tE, 1))
# control: without the relations inside F8 the cover statement is false (so "every sign assignment" must be read "satisfying T8 on F8")
R0 = Ref(11); FS0 = R0.fix_slots(); g0 = R0.weight_counter(FS0)
for q in __import__('itertools').combinations(sorted(R0.F8), 4): R0.chi(q)
with Solver(name='minisat22', bootstrap_with=R0.cl + [[-l for l in R0.cube(c)] for c in cases]) as S4:
    RES['cover']['covered_without_F8_relations'] = not S4.solve(assumptions=g0(3))
print('cover', json.dumps(RES['cover']), flush=True); dump()
# ---------- (b) z3
def z3lit(B, l): return B[abs(l)] if l > 0 else z3.Not(B[abs(l)])
zres = {}
R8 = Ref(11); R8.relations(R8.F8); F8s = R8.fix_slots(); fl = []
for s in F8s: p, m = R8.slot(*s); fl += [p, -m]
B = {i: z3.Bool('v%d' % i) for i in range(1, R8.n + 1)}; s8 = z3.Solver()
for c in R8.cl: s8.add(z3.Or([z3lit(B, l) for l in c]))
s8.push(); s8.add(z3.PbGe([(z3lit(B, l), 1) for l in fl], 4 + 14)); zres['F_ge4'] = str(s8.check()); s8.pop()
s8.push(); s8.add(z3.PbGe([(z3lit(B, l), 1) for l in fl], 3 + 14)); zres['F_ge3'] = str(s8.check())
for c in cases: s8.add(z3.Or([z3lit(B, -l) for l in R8.cube(c)]))
zres['cover_uncovered'] = str(s8.check()); s8.pop()
zres['direct'] = {}
for V in (11, 13, 15):
    Rv = Ref(V); Rv.transfer(); m = V - 8; fl = []; al = []
    for s in Rv.fix_slots(): p, mm = Rv.slot(*s); fl += [p, -mm]
    for s in Rv.arc_slots(): p, mm = Rv.slot(*s); al += [p, -mm]
    B = {i: z3.Bool('v%d' % i) for i in range(1, Rv.n + 1)}; sz = z3.Solver()
    for c in Rv.cl: sz.add(z3.Or([z3lit(B, l) for l in c]))
    sz.add(z3.PbGe([(z3lit(B, l), 1) for l in fl], 3 + 14))
    hi = z3.PbGe([(z3lit(B, l), 1) for l in al], 2 * m + len(al) // 2)
    sz.push(); sz.add(hi); glob = str(sz.check()); sz.pop()          # FIX>=3 and ARC>=2m with no cube: also unsat on real instances
    rr = []
    for i, c in enumerate(cases):
        sz.push()
        for l in Rv.cube(c): sz.add(z3lit(B, l))
        feas = str(sz.check()); sz.add(hi); rr.append([i, feas, str(sz.check())]); sz.pop()
    zres['direct'][V] = dict(FIXge3_ARCge2m_nocube=glob, cases_feasible=sum(r[1] == 'sat' for r in rr), cases_unsat=sum(r[2] == 'unsat' for r in rr), n=len(rr), sec=round(time.time() - t0, 1))
    print('z3', V, json.dumps(zres['direct'][V]), flush=True)
RES['z3'] = zres; print('z3', json.dumps({k: v for k, v in zres.items() if k != 'direct'}), flush=True); dump()
# ---------- (c) fuzz
rng = random.Random(20261204); REAL = {}
for V in (11, 13, 15):
    Rv = Ref(V); Rv.transfer(); gF = Rv.weight_counter(Rv.fix_slots()); gA = Rv.weight_counter(Rv.arc_slots()); REAL[V] = (Rv, gF, gA, Solver(name='minisat22', bootstrap_with=Rv.cl))
Rf, FSf, gef = eight(); Sf = Solver(name='minisat22', bootstrap_with=Rf.cl); names = list(C.FOURS); fz = []; bad = 0; tight = 0
for trial in range(70):
    fixmin = rng.choice([None, 2, 3, 3, 3]); hyp = gef(fixmin) if fixmin is not None else []
    # random phi: random preferred values through random assumptions on a few brackets (dropped if infeasible)
    pre = []
    for four in rng.sample(names, 12):
        l = Rf.cube([(four, rng.choice([1, -1]))])
        if Sf.solve(assumptions=hyp + pre + l): pre += l
    assert Sf.solve(assumptions=hyp + pre); val = set(Sf.get_model())
    phi = [(four, 1 if Rf.cube([(four, 1)])[0] in val else -1) for four in names]
    k = rng.choice([0, 1, 1, 2, 2, 3, 4, 6, 70]); cube = rng.sample(phi, k)
    bits = list(C.ROWS4) + rng.sample([t for t in C.TRIPLES if t not in C.ROWS4], rng.choice([0, 0, 1, 1, 2]))
    T = C.arc_tables(21, 4, 2, bits, cube=cube, fixmin=fixmin, solver=rng.choice(['cadical195', 'glucose4']))
    row = dict(trial=trial, fixmin=fixmin, cube=len(cube), nbits=len(bits), cmp=[])
    for V in (11, 13, 15):
        Rv, gF, gA, Sv = REAL[V]; m = V - 8; a = (gF(fixmin) if fixmin is not None else []) + Rv.cube(cube)
        ex = solve_max(Rv, Sv, gA, a, 2 * m, -(4 * m + 2)); cb = C.chain_bound(T, m); cb = None if cb <= C.NEG // 2 else cb
        row['cmp'].append([m, cb, ex])
        if ex is not None and (cb is None or cb < ex): bad += 1; row['UNSOUND'] = True
        if ex is not None and cb == ex: tight += 1
    fz.append(row)
RES['fuzz'] = dict(trials=len(fz), comparisons=3 * len(fz), chain_below_exact=bad, chain_equals_exact=tight, rows=fz, sec=round(time.time() - t0, 1))
print('fuzz', json.dumps({k: v for k, v in RES['fuzz'].items() if k != 'rows'}), flush=True); dump()
