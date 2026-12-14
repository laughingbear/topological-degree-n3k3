"""P406 (C) exact re-verification of the search's saved states: exact binary-rational g and h, lib15 genericity check, exact X(h),
R^4 recount (check_4d), and for X = k^2 with U > k^2 (or X > k^2) the exact Phi_true (cutting planes + solver-free DFS).
usage: python p406/verify406.py MAXIT FILE.json ...        (cwd work/)"""
import sys, os, json, time
H406 = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H406, 'ref15', 'referee-batch15-2026-12-12', 'code'))
from lib15 import *
MAXIT = int(sys.argv[1])
log = logger(os.path.join(H406, 'out', 'verify406.log'))
log('# command: python p406/verify406.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
res = []
for fn in sys.argv[2:]:
    d = json.load(open(fn)); K = d['K']; K2 = K * K
    log('== %s: k %d, %d saved states, float best X %s' % (fn, K, len(d['saved']), d['best']))
    for n, s in enumerate(d['saved']):
        G = [tuple(Fr(float.fromhex(z)) for z in r) for r in s['g']]; h = [Fr(float.fromhex(z)) for z in s['h']]
        try:
            chirotope(G); F = Flip(G); X, _ = X_of_h(F.P, h); x4, _ = check_4d(G, h)
        except (ValueError, AssertionError) as e:
            log('   #%d: not generic in exact arithmetic (%s) — discarded' % (n, e)); continue
        row = dict(file=fn, n=n, k=K, X_float=s['X'], U_float=s['U'], X=X, x4=x4, U=F.U)
        line = '   #%d: float (X %d, U %d) | exact X(h) %d, R^4 recount %d, U %d' % (n, s['X'], s['U'], X, x4, F.U)
        if X > K2: line += '   *** X > k^2: R1* COUNTEREXAMPLE CANDIDATE ***'
        log(line)
        if X >= K2 and F.U > K2:
            t0 = time.time(); r = F.exact_phi(maxit=MAXIT, seed_h=h)
            if r.get('exact'):
                fmax = (F.U - (r['phi'] + 2)) // 2
                ok, nodes = F.verify_cuts_exact(F.certlist, fmax) if fmax >= 0 else (True, 0)
                x4b, _ = check_4d(G, r['h'])
                log('      exact Phi_true = %d (%s; %d certificates; DFS %s nodes; optimum recounted in R^4: %d; %.0f s)'
                    % (r['phi'], 'verified' if ok else 'MILP only', len(F.certlist), nodes, x4b, time.time() - t0))
                row.update(phi=r['phi'], verified=bool(ok))
            else:
                log('      exact Phi_true not finished: %s, lower %s (%.0f s)' % (r['status'], r.get('lower'), time.time() - t0))
                row.update(phi=None, lower=r.get('lower'))
        res.append(row)
json.dump(res, open(os.path.join(H406, 'out', 'verify406.json'), 'w'), indent=0)
log('done')
