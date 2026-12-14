"""cegar2_421.py -- P421 PH9: one certificate-guided SAT loop over CHIROTOPES with U > B(n)  (chi(012) = +).
Each solver call returns a chirotope chi with U >= B(n) + 1 not yet excluded.  need = ceil((U - B(n)) / 2).  Certificate, in this order:
 (1) `need` disjoint full 2x2 blocks of its crossing table (Lemma G).  Excludes every chirotope whose table contains these blocks and has
     U <= B(n) + 2 need:  clause  (a block cell absent) OR (U >= B(n) + 2 need + 1).
 (2) `need` crossing-disjoint gadgets of type A / B (lib421, exact maximum packing, exact certificate asserted).  The rows of a gadget are
     determined by chi restricted to the gadget's cells (positive 4-sets, cyclic order and iota of a 6-set depend only on the 20 triples
     inside it; which members are crossing pairs depends only on the labels).  Excludes every chirotope that agrees with chi on the triples
     inside the chosen gadgets' cells and has U <= B(n) + 2 need:  clause  (one of those triple signs differs) OR (U >= B(n)+2 need+1).
 (3) the exact LP certificate (lib18).  Excludes exactly this chirotope.  A bound > B(n) is recorded as an (E_LP) FAILURE.
'U >= m' literals as in cegar421 (totalizer over the negated crossing indicators).  At UNSAT every chirotope with U > B(n) is certified."""
import itertools, time, json
from pysat.solvers import Solver
from pysat.card import ITotalizer
import lib18, lib421, sat421, cegar421

def run(N, seconds=600, solver='cadical153', report=60, log=print, state_path=None):
    T, var, cl, ys, pairs = sat421.build(N, None, True); n = N - 1; Bn = lib421.B(n); Lh = len(ys); nT = len(T)
    top = max(max(abs(l) for l in c) for c in cl)
    tot = ITotalizer(lits=[-y for y in ys], ubound=Lh, top_id=top); cl = cl + tot.cnf.clauses
    def G(m): return -tot.rhs[Lh - m]
    yof = dict(zip(pairs, ys)); t0 = time.time(); tl = t0
    stat = dict(N=N, calls=0, t1=0, t2=0, t3=0, fail=[], lp=[], p_pack_fail=[], seenU={}, maxneed=0, t2_types={}, complete=False)
    with Solver(name=solver, bootstrap_with=cl) as S:
        S.add_clause([G(Bn + 1)])
        while True:
            if time.time() - t0 > seconds: break
            if not S.solve(): stat['complete'] = True; break
            m = S.get_model(); x = m[:nT]; tab = tuple(1 if m[y - 1] > 0 else 0 for y in ys); U = sum(tab)
            stat['calls'] += 1; stat['seenU'][U] = stat['seenU'].get(U, 0) + 1
            need = -(-(U - Bn) // 2); stat['maxneed'] = max(stat['maxneed'], need)
            tail = [G(Bn + 2 * need + 1)] if Bn + 2 * need + 1 <= Lh else []
            P = cegar421.max_blocks(tab, pairs)
            if len(P) >= need:
                cells = sorted(set(c for b in P[:need] for c in b)); S.add_clause([-yof[c] for c in cells] + tail); stat['t1'] += 1
            else:
                s = ''.join('+' if v > 0 else '-' for v in x); st = lib18.Struct(N, lib18.chi_from_string(N, s)); assert st.U == U
                g = lib421.G(st); nu, ch = lib421.max_packing(st, g.gad)
                if nu >= need:
                    ch = sorted(ch, key=lambda z: len(z['cells']))[:need]            # prefer type A (one cell)
                    assert lib421.exact_bound(st, [r for z in ch for r in z['rows']]) == U - 2 * need
                    tri = set()
                    for z in ch:
                        for W in z['cells']: tri.update(itertools.combinations(W, 3))
                    S.add_clause([-var[t] if x[var[t] - 1] > 0 else var[t] for t in sorted(tri)] + tail); stat['t2'] += 1
                    k = ''.join(sorted(z['type'] for z in ch)); stat['t2_types'][k] = stat['t2_types'].get(k, 0) + 1
                else:
                    d = lib18.lp_value_exact(st); ok = d['bound'] <= Bn
                    rec = dict(chi=s, U=U, need=need, nu=nu, lp_bound=str(d['bound']), lp_primal=str(d['primal']))
                    stat['p_pack_fail'].append(rec); stat['t3'] += 1
                    (stat['lp'] if ok else stat['fail']).append(rec)
                    S.add_clause([-v for v in x])
            if report and time.time() - tl > report:
                tl = time.time(); log('  ... N=%d: %d calls (blocks %d, gadgets %d, LP %d), failures %d, %.0f s' % (N, stat['calls'], stat['t1'], stat['t2'], stat['t3'], len(stat['fail']), tl - t0))
                if state_path: json.dump(stat, open(state_path, 'w'))
    stat['sec'] = time.time() - t0
    if state_path: json.dump(stat, open(state_path, 'w'))
    return stat
