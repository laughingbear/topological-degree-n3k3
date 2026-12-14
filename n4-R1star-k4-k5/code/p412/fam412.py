"""P412 Part B (prereg 2026-12-12 14:28 PT): sub-relaxations of the edge rule.  A cyclic subsequence of a cycle with <= 2 sign changes
has <= 2 changes, so restricting the variables to a family F of positive 4-sets (crossing pairs always kept) and every cell cycle to
its members of F gives a valid upper bound Phi_F >= Phi_edge.   F = H: crossing pairs only.   F = dom: positive 4-sets containing a
domino {i-1, i}.   MILP = p413/edgecore.phi_edge (verbatim P410 code) on the reduced cycles; floating point, not a certificate.
usage (cwd math-lab/): python p412/fam412.py MODE TAG [args]     MODE thmC kmin kmax | p408 k | paths file[:index] ..."""
import sys, os, json, time, math, glob
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p413'))
from edgecore import structure, phi_edge, to_fr
MODE, TAG = sys.argv[1], sys.argv[2]
LOGF = open('p412/out/fam412_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p412/fam412.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
def has_domino(S): return any(S[t + 1] == S[t] + 1 for t in range(3))
def run(G, name, phi_e=None, tlim=600):
    t0 = time.time(); N = len(G); k = (N - 2) // 2; pos, H, cycles = structure(G); out = dict(name=name, k=k, U=len(H), npos=len(pos), phi_edge_p410=phi_e)
    for fam, keep in (('H', lambda S: S in H), ('dom', has_domino)):
        if os.environ.get('FAM_ONLY') and fam != os.environ['FAM_ONLY']: out['phi_' + fam] = None; out['st_' + fam] = -1; out['ub_' + fam] = None; out['nvar_' + fam] = 0; out['ncyc_' + fam] = 0; continue
        p2 = {S: v for S, v in pos.items() if keep(S) or S in H}
        c2 = [[S for S in c if S in p2] for c in cycles]; c2 = [c for c in c2 if len(c) >= 4]
        val, st, ub = phi_edge(p2, H, c2, tlim=tlim); out['phi_' + fam] = val; out['st_' + fam] = int(st); out['ub_' + fam] = ub; out['nvar_' + fam] = len(p2); out['ncyc_' + fam] = len(c2)
    log('%s: k %d U %d (k^2 %d) pos %d | Phi_H %s (status %s, ub %s; %d cycles) | Phi_dom %s (status %s, ub %s; %d sets, %d cycles) | Phi_edge(P410) %s | %.0f s'
        % (name, k, len(H), k * k, len(pos), out['phi_H'], out['st_H'], out['ub_H'], out['ncyc_H'], out['phi_dom'], out['st_dom'], out['ub_dom'], out['nvar_dom'], out['ncyc_dom'], phi_e, time.time() - t0))
    return out
out = []
if MODE == 'thmC':
    for k in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
        V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
        M = C[0]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
        if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
        P = C[[1 + l for l in range(V - 1)]]; Gf = P @ B.T; Gf /= np.linalg.norm(Gf, axis=1)[:, None]
        out.append(run([tuple(Fr(float(z)) for z in r) for r in Gf], 'ThmC_k%d' % k, k * k))
elif MODE == 'p408':
    k = int(sys.argv[3]); S = json.load(open('p408/out/samples408_k%d.json' % k)); E = {r['name']: r for r in json.load(open('p410/out/edge410_p408_k%d.json' % k))}
    for nm, r in E.items():
        q = int(nm.split('#')[1]); G = [tuple(Fr(float.fromhex(z)) for z in row) for row in S[q]['g']]
        o = run(G, nm, r['phi_edge']); o['phi_true'] = r.get('phi_true'); out.append(o)
elif MODE == 'paths':
    for spec in sys.argv[3:]:
        fn, _, idx = spec.partition(':'); d = json.load(open(fn))
        if 'certs' in d: d = d['certs'][int(idx or 0)]
        out.append(run([tuple(to_fr(x) for x in p) for p in d["g"]], spec, None, tlim=float(os.environ.get("FAM_TLIM", "150"))))
good = [r for r in out if r['phi_H'] is not None and r['phi_dom'] is not None]
if not good: json.dump(out, open('p412/out/fam412_%s.json' % TAG, 'w'), indent=0); sys.exit(0)
log('SUMMARY %s: %d paths | Phi_H > k^2 on %d, max Phi_H - k^2 %s | Phi_dom > k^2 on %d, max Phi_dom - k^2 %s | Phi_dom == Phi_edge(P410) on %d of %d | Phi_H == Phi_edge on %d | not optimal %d'
    % (TAG, len(out), sum(r['phi_H'] > r['k'] ** 2 for r in good), max(r['phi_H'] - r['k'] ** 2 for r in good), sum(r['phi_dom'] > r['k'] ** 2 for r in good), max(r['phi_dom'] - r['k'] ** 2 for r in good),
       sum(r['phi_dom'] == r['phi_edge_p410'] for r in good), sum(r['phi_edge_p410'] is not None for r in good), sum(r['phi_H'] == r['phi_edge_p410'] for r in good), sum(r['st_H'] != 0 or r['st_dom'] != 0 for r in out)))
json.dump(out, open('p412/out/fam412_%s.json' % TAG, 'w'), indent=0)
