"""P407 exact Phi_true on the generated samples (lib15: MILP+greedy lower bound recounted in R^4, cutting planes, solver-free DFS).
usage: python p407/exact407.py SAMPLES.json SHARD NSHARDS MAXIT       (cwd work/)"""
import sys, os, json, time
H407 = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H407, '..', 'p406', 'ref15', 'referee-batch15-2026-12-12', 'code'))
from lib15 import *
SF, SH, NS, MAXIT = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
import re
tag = re.sub(r'^samples40[78]_', '', os.path.basename(SF)).replace('.json', '') + '_sh%d' % SH
OUTD = os.path.dirname(os.path.abspath(SF))   # outputs next to the samples file (p407/out or p408/out)
log = logger(os.path.join(OUTD, 'exact407_%s.log' % tag))
log('# command: python p407/exact407.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
S = json.load(open(SF)); res = []
for n, s in enumerate(S):
    if n % NS != SH: continue
    t0 = time.time(); k = s['k']; K2 = k * k
    G = [tuple(Fr(float.fromhex(z)) for z in r) for r in s['g']]
    try:
        chirotope(G); F = Flip(G)
    except (ValueError, AssertionError) as e:
        log('#%d %s: not generic exactly — skipped' % (n, s['cls'])); continue
    row = dict(n=n, cls=s['cls'], par=s['par'], k=k, U=F.U)
    if F.U == 0:
        row.update(phi=0, verified=True); res.append(row); log('#%d %s: U 0, Phi_true 0' % (n, s['cls'])); continue
    X0, h0, st = F.milp_lower(tlimit=30)
    if X0 is None:
        X0, h0 = F.greedy_up([Fr(0)] * len(G)) if False else (None, None)
    r = F.exact_phi(maxit=MAXIT, seed_h=h0)
    if r.get('exact'):
        fmax = (F.U - (r['phi'] + 2)) // 2
        ok, nodes = F.verify_cuts_exact(F.certlist, fmax) if fmax >= 0 else (True, 0)
        x4, _ = check_4d(G, r['h'])
        row.update(phi=r['phi'], verified=bool(ok), x4=x4, ncert=len(F.certlist))
        log('#%d %s %s: U %d (e %+d) | Phi_true %d (s %d) %s | R^4 %d | certs %d | %.1f s'
            % (n, s['cls'], s['par'], F.U, F.U - K2, r['phi'], K2 - r['phi'], 'EXACT' if ok else 'MILP-only', x4, len(F.certlist), time.time() - t0))
    else:
        row.update(phi=None, lower=r.get('lower'), status=r['status'])
        log('#%d %s: UNSOLVED (%s), lower %s, U %d | %.1f s' % (n, s['cls'], r['status'], r.get('lower'), F.U, time.time() - t0))
    res.append(row)
    json.dump(res, open(os.path.join(OUTD, 'exact407_%s.json' % tag), 'w'))
log('done')
