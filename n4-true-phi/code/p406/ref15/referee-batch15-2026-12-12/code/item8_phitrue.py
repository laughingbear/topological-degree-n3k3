"""Item 8(a) (OWN, optional): EXACT Phi_true on the relaxation-violating paths.
 (1) lower bound: big-M MILP over heights + exact greedy (lib15.Flip.milp_lower); the heights are rational and X(h) is exact; the
     same h is lifted to R^4 (M = e_4) and x is recounted from determinants and cone membership (check_4d): a real vertex value;
 (2) upper bound: combinatorial cutting planes over sign patterns (lib15.Flip.exact_phi), every cut an exact Gordan certificate;
 (3) solver-free confirmation: DFS over flip sets with the stored certificates only (lib15.Flip.verify_cuts_exact): no pattern
     with X >= lower + 2 survives  =>  Phi_true = lower EXACTLY (X = U mod 2, so lower + 1 is impossible).
usage: python code/item8_phitrue.py TAG MAXIT FILE ...      (from the zip root)"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib15 import *
TAG, MAXIT = sys.argv[1], int(sys.argv[2])
log = logger(os.path.join(ROOT, 'out', 'item8_%s.log' % TAG))
log('# command: python code/item8_phitrue.py ' + ' '.join(sys.argv[1:]))
out = []
for fn in sys.argv[3:]:
    G, _ = load_path(os.path.join(ROOT, fn)); N = len(G); k = (N - 2) // 2; F = Flip(G); t0 = time.time()
    X0, h0, st = F.milp_lower(B=1e2, tlimit=60)
    x4, _ = check_4d(G, h0)
    log('== %s: k %d, U %d, k^2 %d | MILP+greedy lower bound X(h) = %d (exact; R^4 recount x = %d) [MILP %s]' % (fn, k, F.U, k * k, X0, x4, st))
    r = F.exact_phi(maxit=MAXIT, seed_h=h0, log=log)
    res = dict(file=fn, k=k, U=F.U, k2=k * k, lower=r.get('phi') if r.get('exact') else r.get('lower'), status=r['status'],
               iters=r['iters'], ncerts=len(F.certlist))
    if r.get('exact'):
        hX = r['h']; X1, _ = X_of_h(F.P, hX); x41, _ = check_4d(G, hX)
        fmax = (F.U - (r['phi'] + 2)) // 2
        ok, nodes = F.verify_cuts_exact(F.certlist, fmax)
        res.update(phi=r['phi'], verified=ok, dfs_nodes=nodes, h=[str(x) for x in hX])
        log('   cutting planes: %d iterations, %d exact certificates; MILP says no pattern above %d survives' % (r['iters'], len(F.certlist), r['phi']))
        log('   solver-free DFS over flip sets of size <= %d with the stored certificates: %s (%s nodes)'
            % (fmax, 'NO pattern with X >= %d survives' % (r['phi'] + 2) if ok else ('FAILED %s' % ok), nodes))
        log('   => Phi_true = %d %s (k^2 %+d); realised by exact h with X(h) = %d, R^4 recount %d'
            % (r['phi'], 'EXACTLY' if ok else '(MILP only)', r['phi'] - k * k, X1, x41))
    else:
        log('   not finished: %s; lower bound %s after %d iterations' % (r['status'], r.get('lower'), r['iters']))
    log('   (%.0f s)' % (time.time() - t0))
    out.append(res)
    json.dump(out, open(os.path.join(ROOT, 'out', 'item8_%s.json' % TAG), 'w'), indent=0)
