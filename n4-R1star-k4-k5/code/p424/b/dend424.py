"""dend424.py -- P424b (Opus 5.5): (D-end) and table-only end rules on every chirotope of the hard N = 10 tables.
usage:  python dend424.py run P R [maxtables]   -> out/dend424_partR.jsonl (resumable by table index), out/dend424_partR.log
        python dend424.py sum P                 -> out/dend424_sum.log
cwd work/p423 (b422.py, p420/lib420.py, out/t423_10_hard.json from python t423p1.py 10)"""
import sys, os, json, time, itertools, collections
sys.path.insert(0, '.'); sys.path.insert(0, 'p420')
import lib420
from b422 import Enc, Bn
N = 10; n = N - 1
def C2(b): return b * (b - 1) // 2
def C3(c): return c * (c - 1) * (c - 2) // 6
def minor_mask(mask, labels):
    m = 0
    for ia, ib, ic in itertools.combinations(range(len(labels)), 3):
        a, b, c = labels[ia], labels[ib], labels[ic]
        if (mask >> (C3(c) + C2(b) + a)) & 1: m |= 1 << (C3(ic) + C2(ib) + ia)
    return m
def phi(Nn, mask):
    ch = lib420.Chi(Nn, mask); pos, H, cells = lib420.structure(ch); R = lib420.rows_of(cells)
    ex, fl = lib420.lp_bound(Nn, pos, H, cells, R)
    return ex, fl, len(H)
def rules(T):
    aL = sum(1 for (i, j) in T if i <= 2); aR = sum(1 for (i, j) in T if j >= n - 1)
    jL = [j for (i, j) in T if i <= 2]; iR = [i for (i, j) in T if j >= n - 1]
    spanL = (max(jL) - 2) if jL else 0; spanR = ((n - 1) - min(iR)) if iR else 0
    small = {'L'} if aL < aR else {'R'} if aR < aL else {'L', 'R'}
    outer = {'L'} if spanL < spanR else {'R'} if spanR < spanL else {'L', 'R'}
    return aL, aR, spanL, spanR, small, outer
if sys.argv[1] == 'run':
    P, R_ = int(sys.argv[2]), int(sys.argv[3]); cap = int(sys.argv[4]) if len(sys.argv) > 4 else None
    from pysat.solvers import Solver
    E = Enc(N); nT = len(E.T)
    hard = [tuple(t) for t in json.load(open('out/t423_10_hard.json'))]
    out = 'out/dend424_part%d.jsonl' % R_; done = set()
    if os.path.exists(out):
        for ln in open(out):
            if ln.endswith('\n'): done.add(json.loads(ln)['k'])
    L = open('out/dend424_part%d.log' % R_, 'a')
    def log(*a):
        s = time.strftime('%H:%M:%S ') + ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n'); L.flush()
    log('# command: python dend424.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/p423); %d tables already done' % len(done))
    F = open(out, 'a'); s = Solver(name='cadical153', bootstrap_with=E.cl); t0 = time.time(); ntab = 0
    for k, tab in enumerate(hard):
        if k % P != R_ or k in done: continue
        if cap is not None and ntab >= cap: break
        ntab += 1; T = [p for p, v in zip(E.pairs, tab) if v]; assum = [(E.y[p] if v else -E.y[p]) for p, v in zip(E.pairs, tab)]
        aL, aR, spanL, spanR, small, outer = rules(T); recs = []
        while s.solve(assumptions=assum):
            Mod = s.get_model(); mask = E.mask(Mod)
            ex, fl, U = phi(N, mask); assert U == len(T), (U, len(T))
            exL, flL, UL = phi(N - 2, minor_mask(mask, list(range(2, N))))
            exR, flR, UR = phi(N - 2, minor_mask(mask, list(range(0, N - 2))))
            dL, dR = fl - flL, fl - flR
            recs.append({'mask': hex(mask), 'U': U, 'phi': round(fl, 6), 'phi_ex': str(ex), 'phiL': round(flL, 6), 'phiR': round(flR, 6),
                         'dL': round(dL, 6), 'dR': round(dR, 6)})
            s.add_clause([-v for v in Mod[:nT] if True] + [-a for a in assum]) if False else s.add_clause([(-v) for v in Mod[:nT]] + [-a for a in assum])
        F.write(json.dumps({'k': k, 'U': len(T), 'aL': aL, 'aR': aR, 'spanL': spanL, 'spanR': spanR, 'small': sorted(small), 'outer': sorted(outer),
                            'chis': recs}) + '\n'); F.flush(); os.fsync(F.fileno())
        if ntab % 20 == 0: log('tables %d, %.0f s' % (ntab, time.time() - t0))
    log('part %d finished: %d tables this run, %.0f s' % (R_, ntab, time.time() - t0))
else:
    P = int(sys.argv[2]); L = open('out/dend424_sum.log', 'w')
    def log(*a):
        s = ' '.join(map(str, a)); print(s); L.write(s + '\n')
    log('# command: python dend424.py sum %d   (cwd work/p423)' % P)
    hard = json.load(open('out/t423_10_hard.json')); ks = collections.Counter(); nchi = 0; fail = []; hist = collections.Counter()
    ok = collections.Counter(); tol = 1e-6; worstmin = None; near = 0
    for R_ in range(P):
        for ln in open('out/dend424_part%d.jsonl' % R_):
            if not ln.endswith('\n'): continue
            d = json.loads(ln); ks[d['k']] += 1
            for c in d['chis']:
                nchi += 1; works = {e for e, v in (('L', c['dL']), ('R', c['dR'])) if v <= n - 2 + tol}
                mn = min(c['dL'], c['dR']); hist[round(mn, 3)] += 1
                if abs(c['dL'] - (n - 2)) < 1e-4 or abs(c['dR'] - (n - 2)) < 1e-4: near += 1
                if worstmin is None or mn > worstmin[0]: worstmin = (mn, c['mask'], d['k'])
                if not works: fail.append((d['k'], c['mask'], c['dL'], c['dR']))
                ok['some'] += bool(works); ok['both'] += works == {'L', 'R'}
                ok['left'] += 'L' in works
                ok['small'] += set(d['small']) <= works or bool(set(d['small']) & works) and len(d['small']) == 1 and False or (set(d['small']) & works == set(d['small']))
                ok['small_any'] += bool(set(d['small']) & works)
                ok['outer'] += set(d['outer']) & works == set(d['outer'])
                ok['outer_any'] += bool(set(d['outer']) & works)
    log('tables done %d of %d (twice: %d); chirotopes %d (expected 28,649)' % (len(ks), len(hard), sum(1 for v in ks.values() if v > 1), nchi))
    log('(D-end) failures (no end with Phi_LP(g) - Phi_LP(minor) <= %d): %d' % (n - 2, len(fail)))
    for f in fail[:20]: log('  FAIL table %d chi %s dL %.6f dR %.6f' % f)
    log('largest min(dL, dR) %.6f (chi %s, table %d); chirotopes with dL or dR within 1e-4 of %d: %d' % (worstmin + (n - 2, near)))
    log('ends that work: some %d, both %d, left %d' % (ok['some'], ok['both'], ok['left']))
    log('rule R_small (every chosen end works): %d; (some chosen end works): %d' % (ok['small'], ok['small_any']))
    log('rule R_outer (every chosen end works): %d; (some chosen end works): %d' % (ok['outer'], ok['outer_any']))
    log('histogram of min(dL, dR): ' + ', '.join('%s:%d' % kv for kv in sorted(hist.items())))
