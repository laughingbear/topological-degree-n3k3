
# prove_branch.py -- Fable 5.2, 2026-12-03.  Finite computation behind Theorem E3 (rule E's upper bound in the transfer relaxation, no
# assumption on any fan, all odd V).   Run:  python3 -I prove_branch.py cover.json certificate_branch.json
# Everything is exact: SAT decisions on 7-, 8- and 9-point models (CaDiCaL) and integer max-plus.
# Pieces of S = w_0 + w_1 + w_t (slots of the three fans, grouped by edge):
#   FIX  = edges (t-1,t), (t,t+1) [pair] and (V-1,0), (0,1), (1,2) [fan t];   ARC1 = edges (2,3) .. (t-2,t-1);   ARC2 = edges (t+1,t+2) .. (V-2,V-1).
# Lemmas verified here (n = number of free points of the arc, tgt(n) = 3n/2 for even n, (3n+1)/2 for odd n):
#   F  : FIX <= 2;                      U : ARC <= tgt(n) for every n >= 1 (both arcs);
#   C_i: under the cube of case i (a few fixed brackets), ARC(arc_i) <= tgt(n) - 1 for every n >= 2 even (even cases) / n >= 1 odd (odd cases);
#   COVER: every fixed configuration with FIX >= 2 satisfies the cube of at least one even case, and of at least one odd case.
# Assembly (hand): S <= max(1 + tgt(n) + tgt(m), 2 + tgt(n) + tgt(m) - 1) = tgt(n) + tgt(m) + 1 = 3b-5 (n, m even), 3b-4 (n, m odd).
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tchain as tc, chain3 as c3
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
CANON = (21, 10)
tup = lambda case: ([tuple(b) for b in case['bits']], [(tuple(f), s) for f, s in case['cube']])

def tables(V, t, arc, bits, cube, shift=0):
    return c3.arc_tables(V, t, arc, bits, cube, c3.arc_points(V, t, arc)[shift])

def fixed_part(V, t, cover):
    M = c3.fix_model(V, t); assert len(M.slots) == 7
    out = {'max_FIX': M.maxweight([])}
    L = [x for p, m in M.slots for x in (p, -m)]
    ge2 = CardEnc.atleast(lits=L, bound=2 + 7, top_id=M.E.nv, encoding=EncType.seqcounter); base = M.E.cl + ge2.clauses
    with Solver(name='cadical195', bootstrap_with=base) as S:
        out['FIX>=2 feasible'] = S.solve(); pats = []
        while S.solve():                                   # the slot patterns with FIX >= 2 (information only)
            mdl = S.get_model(); val = [(1 if mdl[p - 1] > 0 else (-1 if mdl[m - 1] > 0 else 0)) for p, m in M.slots]; pats.append(val)
            S.add_clause([-mdl[v - 1] for pm in M.slots for v in pm])
        out['patterns FIX>=2 (slots: fan0@t-1, fan1@t-1, fan0@t, fan1@t, t@V-1, t@0, t@1)'] = sorted(pats)
    for parity in ('even', 'odd'):
        blocking = [[-s * M.fvar(tuple(f)) for f, s in case['cube']] for case in cover[parity]['cases']]
        with Solver(name='cadical195', bootstrap_with=base + blocking) as S: out['cover_' + parity + ': FIX>=2 and no cube UNSAT'] = not S.solve()
    M.close(); return out

def main(cover_file, out):
    t0 = time.time(); cover = json.load(open(cover_file)); V, t = CANON
    C = {'canonical': list(CANON), 'tgt': 'tgt(n) = (3n+1)//2', 'cover_file_seed': cover['even'].get('seed')}
    # ---- Lemma F and the cover ----
    C['fixed'] = fixed_part(V, t, cover)
    assert C['fixed']['max_FIX'] == 2 and C['fixed']['cover_even: FIX>=2 and no cube UNSAT'] and C['fixed']['cover_odd: FIX>=2 and no cube UNSAT']
    # ---- Lemma U: unconditional arc bounds, all n >= 1 ----
    C['U'] = {}
    for arc in (1, 2):
        T = tables(V, t, arc, c3.ROWS3, [])
        C['U'][str(arc)] = {'tables': T, 'even': c3.all_lengths(T, 'even', 0), 'odd': c3.all_lengths(T, 'odd', 0)}
        assert C['U'][str(arc)]['even']['ok'] and C['U'][str(arc)]['odd']['ok']
    # ---- the cases ----
    C['cases'] = {}
    for parity in ('even', 'odd'):
        L = []
        for case in cover[parity]['cases']:
            bits, cube = tup(case); T = tables(V, t, case['arc'], bits, cube); r = c3.all_lengths(T, parity, 1)
            assert r['ok'], (parity, case)
            L.append({'arc': case['arc'], 'cube': case['cube'], 'bits': case['bits'], 'tables': T, 'all_lengths': r})
        C['cases'][parity] = L
    # ---- order-type independence: the same tables on other instances (even AND odd t), other steps of the arc ----
    indep = []
    for (V2, t2, sh) in ((25, 12, 2), (19, 8, 0), (27, 16, 3), (21, 9, 1), (23, 11, 0), (25, 15, 2), (13, 6, 0), (11, 6, 0)):
        ok = {'fixed': fixed_part(V2, t2, cover) == C['fixed']}
        for arc in (1, 2): ok['U' + str(arc)] = tables(V2, t2, arc, c3.ROWS3, [], min(sh, len(c3.arc_points(V2, t2, arc)) - 2)) == C['U'][str(arc)]['tables']
        if (V2, t2) in ((25, 12), (21, 9), (11, 6)):                         # all case tables: one even-t, one odd-t, and the shortest instance
            for parity in ('even', 'odd'):
                for i, case in enumerate(C['cases'][parity]):
                    bits, cube = tup(case); s2 = min(sh, len(c3.arc_points(V2, t2, case['arc'])) - 2)
                    ok[parity + str(i)] = tables(V2, t2, case['arc'], bits, cube, s2) == case['tables']
        assert all(ok.values()), (V2, t2, [k for k, v in ok.items() if not v])
        indep.append({'V': V2, 't': t2, 'shift': sh, 'checked': sorted(ok.keys())})
    C['independence'] = indep
    C['seconds'] = round(time.time() - t0, 1); json.dump(C, open(out, 'w'))
    print('fixed:', {k: v for k, v in C['fixed'].items() if not k.startswith('patterns')})
    print('patterns with FIX >= 2:', [v for k, v in C['fixed'].items() if k.startswith('patterns')][0])
    for arc in ('1', '2'): print('U arc', arc, {p: (C['U'][arc][p]['k0'], C['U'][arc][p]['bounds']) for p in ('even', 'odd')})
    for parity in ('even', 'odd'):
        L = C['cases'][parity]
        print(parity, 'cases:', len(L), '| arc 1:', sum(c['arc'] == 1 for c in L), '| arc 2:', sum(c['arc'] == 2 for c in L), '| state bits:', sorted(set(len(c['bits']) for c in L)),
              '| k0 values:', sorted(set(c['all_lengths']['k0'] for c in L)), '| table entries:', sum(len(c['tables']['W']) ** 2 + 2 * len(c['tables']['L']) for c in L))
    print('independence instances:', [(d['V'], d['t'], len(d['checked'])) for d in indep], '| seconds', C['seconds'])
    print('THEOREM E3 COMPUTATION: ALL ASSERTIONS PASSED')

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else 'certificate_branch.json')
