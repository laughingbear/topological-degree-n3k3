
# sample_check.py -- Fable 5.2, 2026-12-03.  Soundness sanity check (not part of the proof): sampled solutions of the FULL transfer
# instance, evaluated with refenc.py's evaluator, against the certificate: every edge weight <= its table entry at the states read off the
# solution (unconditional tables always; case tables whenever the case's cube holds); FIX <= 2; ARC <= tgt; FIX = 2 => some cube holds
# and that arc is short.   Run: python3 -I sample_check.py certificate_branch.json out.jsonl
import sys, os, json, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tchain as tc, tri, chain3 as c3, refenc as rf
NEG = c3.NEG
def check_model(V, t, chi, C, parity):
    L = c3.lab(V, t); N = {0: (), 1: (0,), t: (0, 1)}
    wt = lambda e: sum(rf.ev_slot(chi, V, u, N[u], j) for (u, j) in c3.edge_slots(V, t, e))
    st = lambda bits, p: sum((chi[tuple(sorted([L[a] for a in b] + [p]))] == 1) << i for i, b in enumerate(bits))
    FIX = sum(wt(e) for e in c3.FIX_EDGES(V, t)); tot = {}; nchk = 0; viol = []
    S = sum(rf.ev_w(chi, V, u, N[u]) for u in (0, 1, t))
    def arc_check(arc, T, bits, label):
        nonlocal nchk
        pts = c3.arc_points(V, t, arc); ed = c3.arc_edges(V, t, arc); q = [st(bits, p) for p in pts]
        items = [(ed[0], T['L'][q[0]])] + [(ed[i + 1], T['W'][q[i]][q[i + 1]]) for i in range(len(pts) - 1)] + [(ed[-1], T['R'][q[-1]])]
        for e, bound in items:
            nchk += 1
            if wt(e) > bound: viol.append((label, e, wt(e), bound))
    for arc in (1, 2):
        tot[arc] = sum(wt(e) for e in c3.arc_edges(V, t, arc)); n = len(c3.arc_points(V, t, arc))
        if tot[arc] > c3.tgt(n): viol.append(('U total', arc))
        arc_check(arc, C['U'][str(arc)]['tables'], c3.ROWS3, 'U%d' % arc)
    assert S == FIX + tot[1] + tot[2]
    if FIX > 2: viol.append(('FIX', FIX))
    holds = []
    for i, case in enumerate(C['cases'][parity]):
        if all(chi[tuple(sorted(L[a] for a in f))] == s for f, s in case['cube']):
            holds.append(i); arc = case['arc']; arc_check(arc, case['tables'], [tuple(b) for b in case['bits']], parity + str(i))
            if tot[arc] > c3.tgt(len(c3.arc_points(V, t, arc))) - 1: viol.append(('case total', i))
    if FIX == 2 and not holds: viol.append(('no cube',))
    return {'S': S, 'FIX': FIX, 'cases_holding': len(holds), 'step_checks': nchk, 'viol': viol}
def main(cert, out):
    C = json.load(open(cert)); rng = random.Random(5); f = open(out, 'w'); grand = [0, 0, 0]
    for (V, t) in ((13, 6), (13, 7), (15, 8), (15, 9), (17, 8), (17, 10), (17, 11), (19, 10), (19, 12), (19, 9)):
        b = (V - 3) // 2; parity = 'even' if t % 2 == 0 else 'odd'; E = tri.full(V, t); sl, P = tri.pieces(V, t); O = tri.Opt(E)
        allS = P['FIX'] + P['ARC1'] + P['ARC2']; mx = 3 * b - (5 if parity == 'even' else 4); nvars0 = len(E.vid); keys = list(E.vid.items())
        rec = {'V': V, 't': t, 'models': 0, 'step_checks': 0, 'violations': 0, 'with FIX=2': 0, 'S hist': {}}
        for it in range(60):
            a = list(O.ge(allS, mx - rng.choice((0, 0, 1, 2, 4, 8))))
            if rng.random() < 0.5: a += O.ge(P['FIX'], 2)
            if rng.random() < 0.3: a += O.ge(P['ARC1'], c3.tgt(t - 4) - rng.choice((0, 1)))
            if rng.random() < 0.3: a += O.ge(P['ARC2'], c3.tgt(V - t - 3) - rng.choice((0, 1)))
            a += [v * rng.choice((1, -1)) for _, v in rng.sample(keys, 6)]
            if not O.solve(a): continue
            mdl = O.S.get_model(); chi = {Sx: (1 if mdl[v - 1] > 0 else -1) for Sx, v in keys}
            r = check_model(V, t, chi, C, parity); rec['models'] += 1; rec['step_checks'] += r['step_checks']; rec['violations'] += len(r['viol'])
            rec['with FIX=2'] += (r['FIX'] == 2); rec['S hist'][str(r['S'] - 3 * b)] = rec['S hist'].get(str(r['S'] - 3 * b), 0) + 1
            assert not r['viol'], (V, t, r)
        f.write(json.dumps(rec) + '\n'); print(rec, flush=True); grand[0] += rec['models']; grand[1] += rec['step_checks']; grand[2] += rec['violations']
    print('models', grand[0], '| step checks', grand[1], '| violations', grand[2])
if __name__ == '__main__': main(sys.argv[1], sys.argv[2])
