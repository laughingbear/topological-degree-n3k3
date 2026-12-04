
# sample_check4.py -- Fable 5.2, 2026-12-03. Semantic check of the two-pair certificate on sampled models of the FULL transfer instance.
# Slot values are evaluated with the referee evaluator refenc.ev_slot (E3 bundle; shares no code with tp.py / chain4.py).
# For every model: S = FIX + ARC1 + ARC2; FIX <= 3; ARC <= 2n; S <= law-3; every case whose cube holds: ARC(arc) <= 2n-k, each edge total
# <= the case's table entry at the states read off the model; the cover statement.
import sys, os, json, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chain4 as c4
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def jload(p):
    import gzip
    if not os.path.exists(p) and os.path.exists(p + '.gz'): p = p + '.gz'
    return json.load(gzip.open(p, 'rt') if p.endswith('.gz') else open(p))

def cls(n): return '2_3' if n == 2 else '4_1' if n % 2 == 0 else '1_4' if n == 1 else '3_2'
def main(refdir, logdir, out):
    sys.path.insert(0, refdir); import refenc
    P = {c: jload(f'{logdir}/prove4_{c}.json') for c in ('2_3', '4_1', '1_4', '3_2')}; rng = random.Random(5); tot = dict(models=0, edge_checks=0, case_hits=0, violations=0)
    for (V, z) in ((13, 5), (13, 6), (13, 7), (13, 8), (15, 6), (15, 7), (15, 9), (15, 10), (17, 8), (17, 11), (19, 9), (19, 12)):
        n, m = z - 4, V - z - 4; C = P[cls(n)]; st = C['starts']; assert n >= st[0] and m >= st[1] and (n - st[0]) % 2 == 0 and (m - st[1]) % 2 == 0 and C['all_cases_ok']
        order = c4.order(z); E = tp.build(V, order, 'transfer'); L = c4.lab(V, z); law = 4*E.b - 6; terms = E.terms(); lits = []
        for (u, j) in terms: p, mm = E.slot(u, j); lits += [p, -mm]
        nm = 0; t0 = time.time()
        for K in (law - 3, law - 3, law - 4, law - 6):
            cd = CardEnc.atleast(lits=lits, bound=K + len(terms), top_id=E.nv, encoding=EncType.seqcounter)
            with Solver(name='cadical195', bootstrap_with=E.cl + cd.clauses) as S:
                for _ in range(12):
                    vs = rng.sample(sorted(E.vid.values()), 4)
                    if not S.solve(assumptions=[v * rng.choice((1, -1)) for v in vs]): continue
                    mdl = S.get_model(); chi = {T: (1 if mdl[v-1] > 0 else -1) for T, v in E.vid.items()}; nm += 1
                    val = {(u, j): refenc.ev_slot(chi, V, u, order[:order.index(u)], j) for (u, j) in terms}
                    edge = lambda e: sum(val[t] for t in c4.edge_slots(V, z, e))
                    FIX = sum(edge(e) for e in c4.FIX_EDGES(V, z)); A = {a: sum(edge(e) for e in c4.arc_edges(V, z, a)) for a in (1, 2)}; S_ = sum(val.values())
                    bad = []
                    if S_ != FIX + A[1] + A[2] or S_ < K: bad.append('sum')
                    if FIX > 3 or A[1] > 2*n or A[2] > 2*m or S_ > law - 3: bad.append('bounds')
                    fb = lambda four: chi[tuple(sorted(L[x] for x in four))]
                    hold = {1: 0, 2: 0}
                    for c in C['cases']:
                        if not all(fb(f) == s for f, s in c['cube']): continue
                        a, k = c['arc'], c['k']; hold[a] = max(hold[a], k); tot['case_hits'] += 1; na = n if a == 1 else m
                        if A[a] > 2*na - k: bad.append('case')
                        pts = c4.arc_points(V, z, a); ed = c4.arc_edges(V, z, a); T = c['tables']
                        q = [sum(((chi[tuple(sorted([L[x] for x in b] + [p]))] == 1) << i) for i, b in enumerate(c['bits'])) for p in pts]
                        chk = [(edge(ed[0]), T['L'][q[0]]), (edge(ed[-1]), T['R'][q[-1]])] + [(edge(ed[i+1]), T['W'][q[i]][q[i+1]]) for i in range(len(pts) - 1)]
                        tot['edge_checks'] += len(chk)
                        if any(x > y for x, y in chk): bad.append('table')
                    if FIX >= 2 and hold[1] + hold[2] == 0: bad.append('cover2')
                    if FIX >= 3 and not (max(hold.values()) == 2 or (hold[1] >= 1 and hold[2] >= 1)): bad.append('cover3')
                    tot['violations'] += len(bad)
                    if bad: print('VIOLATION', V, z, bad, flush=True)
        tot['models'] += nm; print(V, z, 'class', cls(n), 'models', nm, round(time.time()-t0, 1), flush=True)
    print(tot); json.dump(tot, open(out, 'w'))
if __name__ == '__main__': main(*sys.argv[1:4])
