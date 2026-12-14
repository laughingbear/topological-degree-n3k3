"""P414 Part B: Duet's t3 configurations, regenerated exactly as t3.py's __main__ does (same seed, same order), with exact Phi_true
(lib15: MILP lower bound, cutting planes, solver-free DFS check, as p407/exact407.py) and Phi_OM from p414/om414.py's functions,
side by side with t3's own Phi_OM / Phi_edge / height-MILP Phi_true.   usage: python p414/duet414.py K SEED NR   (cwd work/)"""
import sys, os, time, json
W = os.getcwd()
sys.path.insert(0, os.path.join(W, 'p414', 'duet')); sys.path.insert(0, os.path.join(W, 'p406', 'ref15', 'referee-batch15-2026-12-12', 'code'))
K, SEED, NR = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
import numpy as np
import t3                                   # Duet: Conf, zigzag, build, phi_true (height MILP)
from lib15 import Flip, chirotope, check_4d
from fractions import Fraction as Fr
src = open(os.path.join(W, 'p414', 'om414.py')).read().split('out = []\ndef run')[0]
argv0 = sys.argv; sys.argv = ['p414/om414.py', 'duet', 'duet_k%d' % K]; ns = {'__file__': os.path.join(W, 'p414', 'om414.py')}
exec(compile(src, 'om414', 'exec'), ns); sys.argv = argv0
log = ns['log']; log('# (functions of om414 loaded by) python p414/duet414.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
rng = np.random.default_rng(SEED); N = 2 * K + 2
def pert(scale):
    while True:
        Z = t3.zigzag(N); G = [tuple(int(round(x * 1000 + rng.normal() * scale * 1000 * max(1, abs(x)))) for x in g) for g in Z.G]
        C = t3.Conf(G)
        if C.generic(): return C
def sph():
    while True:
        C = t3.Conf([tuple(int(round(x)) for x in rng.normal(size=3) * 1000) for _ in range(N)])
        if C.generic() and len(C.pairs()) >= K * K - 2: return C
confs = [("zigzag", t3.zigzag(N))] + [(f"pert0.3_{t}", pert(0.3)) for t in range(NR)] + [(f"sphere{t}", sph()) for t in range(NR)]
out = []
for name, C in confs:
    t0 = time.time(); G = [tuple(Fr(x) for x in g) for g in C.G]
    chirotope(G); F = Flip(G); exact = None; ok = None
    if F.U == 0: exact, ok = 0, True
    else:
        X0, h0, st = F.milp_lower(tlimit=30); r = F.exact_phi(maxit=3000, seed_h=h0)
        if r.get('exact'):
            fmax = (F.U - (r['phi'] + 2)) // 2
            ok, _ = F.verify_cuts_exact(F.certlist, fmax) if fmax >= 0 else (True, 0); exact = r['phi']
    circ, D, tabs = ns['setup'](G); pos, H, cyc = ns['structure'](G)
    v, st2, ub, s = ns['phi_om'](G, circ, D, tabs, H, 300)
    om3, U3, _ = t3.build(C, True, False); ed3, _, _ = t3.build(C, False, True); tr3 = t3.phi_true(C)
    log('k=%d %s: U %d | exact Phi_true %s (verified %s) | Duet height-MILP Phi_true %d | Phi_OM om414 %s (status %d) | Phi_OM t3 %.0f | Phi_edge t3 %.0f | k^2 %d | %.0f s'
        % (K, name, F.U, exact, ok, tr3, v, st2, om3, ed3, K * K, time.time() - t0))
    out.append(dict(name=name, k=K, U=F.U, phi_true=exact, verified=ok, duet_true=tr3, phi_om=v, om_t3=round(om3), edge_t3=round(ed3)))
json.dump(out, open('p414/out/duet414_k%d.json' % K, 'w'), indent=0)
