# verifyB.py -- P134/P135 verification of a levelled growth cover for a one-block shape (U3, SLOPE as in cover3b.py).
# verify3b.py -- P134 verification of Lemma B3 (3-block growth): (1) FIX range in the 5-point model at V = 21, 25 (CaDiCaL + Glucose 4);
# (2) for each level f: the union of the cases' cubes covers every phi with FIX = f (blocked cubes => UNSAT), every kept case is needed;
# (3) every case's chain at V = 25 labels with Glucose 4: ARC <= m - f for every even m >= 4 (period check, slope 1 per point: +2 per 2 points);
# (4) NEGATIVE CONTROL: with target m - f - 1 at least one case per level must FAIL; (5) direct real-instance checks V = 11..17: cube + FIX = f + ARC >= m - f + 1 UNSAT.
# Usage: python3 -I verify3b.py out.json res_c0_L-1.json res_c0_L0.json res_c0_L1.json
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chaingen2 as G
from pysat.solvers import Solver
from pysat.card import ITotalizer
out = sys.argv[1]; U = tuple(int(x) for x in os.environ.get('U3', '0,1,2').split(',')); SN, SD, CONST = (int(x) for x in os.environ.get('SLOPE', '1/1/0').split('/'))
PER = 2 * SD if SN % 2 else SD; PER = max(PER, 2); INC = SN * PER // SD; t0 = time.time(); R = {'U': U, 'slope': [SN, SD], 'const': CONST}
def TG(n, f, d=0): return (SN * n) // SD + CONST - f - d
def chk(T, f, d=0):
    N0 = 4 + ((25 - len(G.Shape(25, U).F)) % 2)
    return all(check(T, n0, PER, INC, lambda n: TG(n, f, d)) for n0 in range(N0, N0 + PER, 2))
def at(S, V): return tuple(sorted(x % V for x in S))
def check(T, n0, step, inc, tgt, kmax=40):
    v = T['L']
    for _ in range(n0 - 1): v = G.mp_vm(v, T['W'])
    for k in range(kmax):
        n = n0 + step * k; bd = G.mp_dot(v, T['R'])
        if bd > tgt(n): return False
        w = v
        for _ in range(step): w = G.mp_vm(w, T['W'])
        if all((not G.fin(wi)) or (G.fin(vi) and wi <= vi + inc) for wi, vi in zip(w, v)): return True
        v = w
    return False
R['fix_range'] = {}
for V in (21, 25):
    for solver in ('cadical195', 'glucose4'):
        sh = G.Shape(V, U); r = {}
        for f in range(-6, 7):
            M = G.Model(sh, (), sh.fix_edges, solver, fixmin=f, fixmax=f); r[f] = M.S.solve(assumptions=M.base); M.close()
        R['fix_range'][f'{V}/{solver}'] = r
levels = {}
for fn in sys.argv[2:]:
    d = json.load(open(fn)); levels[d['LEVEL']] = [([(tuple(f), s) for f, s in c['cube']], [tuple(t) for t in c['bits']]) for c in d['cases']]
R['levels'] = {}
V = 25; sh = G.Shape(V, U)
for f, cases in levels.items():
    rec = {'ncases': len(cases)}
    def covered(cs):
        M = G.Model(sh, (), sh.fix_edges, 'glucose4', fixmin=f, fixmax=f)
        for c, _ in cs: M.S.add_clause([-M.var(at(fq, V)) * s for fq, s in c])
        r = not M.S.solve(assumptions=M.base); M.close(); return r
    rec['union_covers'] = covered(cases)
    keep = list(cases)                                   # greedy minimisation, then every kept case is needed
    for c in list(keep):
        trial = [x for x in keep if x is not c]
        if covered(trial): keep = trial
    cases = keep; rec['nkept'] = len(cases); rec['each_needed'] = all(not covered([c for k, c in enumerate(cases) if k != i]) for i in range(len(cases)))
    levels[f] = cases
    ok = []; neg = []
    for cube, bits in cases:
        T = G.tables(sh, [at(t, V) for t in bits], cube=[(at(fq, V), s) for fq, s in cube], solver='glucose4', fixmin=f, fixmax=f)
        ok.append(chk(T, f)); neg.append(chk(T, f, 1))
    rec['chain_V25_glucose_all_ok'] = all(ok); rec['control_target_minus_1_fails_somewhere'] = not all(neg); rec['control_fail_count'] = sum(1 for x in neg if not x)
    R['levels'][f] = rec; print(f, rec, flush=True)
# direct checks on real transfer instances
R['kept_cases'] = {f: [{'cube': [[list(fq), s] for fq, s in c], 'bits': [list(t) for t in b]} for c, b in cs] for f, cs in levels.items()}
R['direct'] = {}; viol = 0; n = 0
for Vr in (11, 13, 15, 17):
    s2 = G.Shape(Vr, U); m = Vr - len(s2.F)
    if m < 4: continue
    E = tp.build(Vr, U, 'transfer'); fe = set(s2.fix_edges)
    A = [E.slot(u, j) for (u, j) in E.terms() if j not in fe]; an = [l for p, mm in A for l in (-p, mm)]
    Fs = [E.slot(u, j) for (u, j) in E.terms() if j in fe]; fn = [l for p, mm in Fs for l in (-p, mm)]; fp = [l for p, mm in Fs for l in (p, -mm)]
    ft = ITotalizer(lits=fn, ubound=len(fn), top_id=E.nv); ft2 = ITotalizer(lits=fp, ubound=len(fp), top_id=ft.top_id); at_ = ITotalizer(lits=an, ubound=len(an), top_id=ft2.top_id)
    S = Solver(name='cadical195', bootstrap_with=E.cl + ft.cnf.clauses + ft2.cnf.clauses + at_.cnf.clauses)
    for f, cases in levels.items():
        base = [-at_.rhs[len(an) - (TG(m, f) + 1 + len(A))]]
        kk = len(fn) - (f + len(Fs));  base += [-ft.rhs[kk]] if kk < len(fn) else []
        k2 = len(Fs) + f; base += [-ft2.rhs[k2]] if k2 < len(fp) else []
        for cube, _ in cases:
            n += 1; r = S.solve(assumptions=base + [E.var(list(at(fq, Vr))) * s for fq, s in cube]); viol += r
    S.delete()
R['direct'] = {'checks': n, 'violations': viol}; R['sec'] = round(time.time() - t0, 1)
json.dump(R, open(out, 'w'), indent=1); print(json.dumps(R))
