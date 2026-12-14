"""Item 2(b) and item 8(a) (OWN): exact flip certificates on the relaxation-violating paths.
For each path: U, k^2, the claimed flip depth m (smallest m with U - 2(m+1) <= k^2, as in CLAIMS 2c);
 (1) BRUTE FORCE: every sign pattern with <= m flips from iota gets an exact Gordan certificate (lambda >= 0, sum 1,
     sum lambda_p s_p alpha_p = 0 in Q^N) or an exact realisation;
 (2) TREE (own hitting-set algorithm, lib15.Flip.tree): continued past m until a realisable pattern is found (then Phi_true is
     EXACT: U - 2d) or the node cap / depth cap is reached (then an exact upper bound U - 2(d+1)).
The root certificate (all-iota pattern) is printed in full.
usage: python code/item2_flip.py TAG BRUTE(0/1) MAXDEPTH NODECAP FILE[:index] ...      (from the zip root)"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib15 import *
TAG, BRUTE, MAXD, CAP = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
log = logger(os.path.join(ROOT, 'out', 'item2_%s.log' % TAG))
log('# command: python code/item2_flip.py ' + ' '.join(sys.argv[1:]))
allres = []
specs = []
for spec in sys.argv[5:]:
    fn, _, sel = spec.partition(':')
    if sel == 'all':
        specs += [(fn, i) for i in range(len(json.load(open(os.path.join(ROOT, fn)))['certs']))]
    else: specs.append((fn, int(sel) if sel else None))
QUIET = len(specs) > 12
for fn, idx in specs:
    G, meta = load_path(os.path.join(ROOT, fn), idx)
    N = len(G); k = (N - 2) // 2; F = Flip(G); U = F.U; t0 = time.time()
    m = 0
    while U - 2 * (m + 1) > k * k: m += 1
    log('== %s[%s]: k %d, N %d, U %d, k^2 %d, U - k^2 = %d; X(h) = U - 2 #flips, so Phi_true <= k^2 needs every pattern with <= %d flips '
        'unrealisable (bound U - 2(m+1) = %d)' % (fn, idx, k, N, U, k * k, U - k * k, m, U - 2 * (m + 1)))
    st, c = F.decide([])
    if st == 'U' and not QUIET:
        log('   root certificate (all-iota unrealisable): support %d pairs: %s' % (len(c), ', '.join('%s:%.4g' % (F.P[p][0], float(v)) for p, v in sorted(c.items()))))
    r = dict(file=fn, idx=idx, k=k, N=N, U=U, m=m)
    if BRUTE:
        out, supp = F.enumerate(m, log=log)
        ok = all(v[0] == v[1] for v in out.values())
        r['brute'] = {str(a): b for a, b in out.items()}; r['brute_ok'] = ok
        log('   BRUTE FORCE: all %d patterns with <= %d flips certified unrealisable: %s (supports %d..%d)  => Phi_true <= %d'
            % (sum(v[1] for v in out.values()), m, ok, min(supp) if supp else -1, max(supp) if supp else -1, U - 2 * (m + 1)) if ok else
            '   BRUTE FORCE: NOT all certified: %s' % out)
    T = F.tree(MAXD if MAXD >= 0 else m, log=None if QUIET else log, nodecap=CAP)
    dc = T['depth_counts']; last = dc[-1]
    if T['realisable'] is not None:
        d, flips, h = T['realisable']
        X, _ = X_of_h(F.P, [Fr(x) for x in h])
        log('   TREE: every pattern with <= %d flips unrealisable; a REALISABLE pattern with %d flips %s (exact h, X(h) = %d)'
            ' => Phi_true = %d EXACTLY (k^2 %+d)' % (d - 1, d, [F.P[p][0] for p in flips], X, U - 2 * d, U - 2 * d - k * k))
        r['phi_true'] = U - 2 * d; r['realising_h'] = h
    else:
        dfull = max([x[0] for x in dc if x[2] == x[1]] + [-1])
        log('   TREE: every node up to depth %d certified (no realisable pattern found; %s) => Phi_true <= %d (k^2 %+d)'
            % (dfull, 'node cap' if T.get('capped') else 'depth cap', U - 2 * (dfull + 1), U - 2 * (dfull + 1) - k * k))
        r['phi_true_upper'] = U - 2 * (dfull + 1)
    r['tree'] = dc; r['seconds'] = round(time.time() - t0, 1); r['lps'] = F.nlp
    r['root_cert'] = {str(F.P[p][0]): str(v) for p, v in c.items()} if st == 'U' else None
    log('   (%.0f s, %d LPs)' % (time.time() - t0, F.nlp))
    allres.append(r)
    json.dump(allres, open(os.path.join(ROOT, 'out', 'item2_%s.json' % TAG), 'w'), indent=0)
if len(allres) > 1:
    import collections
    summ = collections.defaultdict(list)
    for r in allres: summ[(r['k'], r['U'])].append(r.get('phi_true_upper', r.get('phi_true')))
    log('SUMMARY by (k, U): ' + '; '.join('k %d U %d: %d paths, bound(s) %s, all <= k^2: %s' % (k, U, len(v), sorted(set(v)), all(x is not None and x <= k * k for x in v))
                                    for (k, U), v in sorted(summ.items())))
