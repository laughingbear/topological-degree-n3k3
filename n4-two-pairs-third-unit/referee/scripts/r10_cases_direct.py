
# r10_cases_direct.py -- referee: every case lemma tested WITHOUT the chain, on real cycle instances (all T8 relations of the whole cycle,
# the arc's own slots): cube => exact max ARC <= 2n - k at n = start and start+2 (other arc at its class start).
# Control: the same at n = start-2 where that exists (V = 11): failures are expected there (thresholds). usage: r10_cases_direct.py pkgdir out.json
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import ref2
pk, out = sys.argv[1], sys.argv[2]; res = {}; rows = []
for cl in ('2_3', '4_1', '1_4', '3_2'):
    cases = json.load(open('%s/logs/prove4_%s.json' % (pk, cl)))['cases']; st = {1: int(cl[0]), 2: int(cl[2])}
    for a in (1, 2):
        for d in (0, 2, -2):
            n = st[a] + d; o = st[3 - a]
            if n < 1: continue
            nn, mm = (n, o) if a == 1 else (o, n); V = nn + mm + 8; z = nn + 4; t0 = time.time()
            M = ref2.Model(V, z, (), ref2.arc_edges(V, z, a), solver='glucose4', allrel=True); assert M.ns == 4 * n + 2
            free = M.maxw([]); fails = tight = infeas = cnt = 0
            for i, c in enumerate(cases):
                if c['arc'] != a: continue
                w = M.maxw(M.cube([(tuple(f), s) for f, s in c['cube']])); cnt += 1; tgt = 2 * n - c['k']
                infeas += (w == ref2.NEG); fails += (w > tgt); tight += (w == tgt); rows.append([cl, i, a, c['k'], n, V, z, w])
            r = dict(cls=cl, arc=a, n=n, V=V, z=z, role=('lemma' if d >= 0 else 'control_below_start'), free_max=free, cases=cnt, fails=fails, tight=tight, cube_infeasible=infeas, sec=round(time.time() - t0, 1))
            res['%s/arc%d/n%d' % (cl, a, n)] = r; print(json.dumps(r), flush=True); M.S.delete()
json.dump(dict(summary=res, rows=rows), open(out, 'w'))
