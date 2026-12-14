"""Item 2(b) (OWN): portable certificate files and a solver-free re-check.
mode 'make': run the flip tree to the claimed depth m and write out/certs_TAG.json = for each certified node its flip set and the
             SUPPORT of its Gordan certificate (lambda is recomputed exactly from the support, so the file stays small);
mode 'check': with no LP solver at all, (i) recompute lambda on every support by exact rational null space (must be 1-dimensional
             and strictly positive after normalisation, and sum lambda_p s_p alpha_p = 0), (ii) run the DFS over flip sets of size
             <= m with these certificates only: no flip set may survive  =>  Phi_true <= U - 2(m+1).
usage: python code/item2_certs.py make TAG FILE M  |  python code/item2_certs.py check TAG      (from the zip root)"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib15 import *
mode, TAG = sys.argv[1], sys.argv[2]
CF = os.path.join(ROOT, 'out', 'certs_%s.json' % TAG)
if mode == 'make':
    fn, m = sys.argv[3], int(sys.argv[4])
    G, _ = load_path(os.path.join(ROOT, fn)); F = Flip(G)
    T = F.tree(m)
    assert all(x[2] == x[1] for x in T['depth_counts']), T['depth_counts']
    json.dump(dict(path=fn, m=m, U=F.U, nodes=[[list(G_), sorted(int(p) for p in c)] for G_, c in T['certs'].items()]), open(CF, 'w'))
    print('wrote %s: %d certified nodes, depth %d' % (CF, len(T['certs']), m))
else:
    log = logger(os.path.join(ROOT, 'out', 'certs_%s_check.log' % TAG))
    log('# command: python code/item2_certs.py check ' + TAG)
    D = json.load(open(CF)); G, _ = load_path(os.path.join(ROOT, D['path'])); N = len(G); k = (N - 2) // 2
    P = crossing_pairs(G); U = len(P); io = [x for _, _, x in P]; assert U == D['U']
    vec = [[al.get(r, Fr(0)) for r in range(N)] for _, al, _ in P]
    t0 = time.time(); good = 0; cl = []
    for flips, S in D['nodes']:
        s = list(io)
        for p in flips: s[p] = -s[p]
        B = nullspace_exact([[s[p] * vec[p][r] for r in range(N)] for p in S], N)
        ok = len(B) == 1
        if ok:
            v = B[0]
            if all(x <= 0 for x in v): v = [-x for x in v]
            ok = all(x > 0 for x in v)
            if ok:
                tot = sum(v); lam = [x / tot for x in v]
                ok = all(sum(lam[q] * s[S[q]] * vec[S[q]][r] for q in range(len(S))) == 0 for r in range(N))
        good += ok; cl.append((s, S))
    F = Flip.__new__(Flip); F.iota = io; F.U = U
    res, nodes = F.verify_cuts_exact(cl, D['m'])
    log('%s: k %d U %d k^2 %d | %d/%d supports give an exact positive certificate (no LP used) | DFS over flip sets of size <= %d: %s (%d nodes)'
        ' => Phi_true <= U - 2(m+1) = %d (k^2 %+d)   [%.0f s]'
        % (D['path'], k, U, k * k, good, len(D['nodes']), D['m'], 'none survives' if res else 'SURVIVOR %s' % nodes, nodes,
           U - 2 * (D['m'] + 1), U - 2 * (D['m'] + 1) - k * k, time.time() - t0))
