"""The adjacent-transposition labelling Z_k: boundary of the cyclic polytope C(N, N-4) with label order (1,0,3,2,5,4,...), realised by
g_l = (-1)^l (y_{p(l)}, 1), y on a circle (p(l) = l+1 for even l, l-1 for odd l).  Computes U, U_free and LP / MILP values.
Usage: swapfam.py N [what...]  what in {face, fstar, gap5, tri}"""
import sys, time, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p359'))
import famlib
from famlib import Setting, phi_fam, FAMS
N = int(sys.argv[1]); what = sys.argv[2:]; famlib.NN[0] = N
S = Setting(N); k = S.k; n = N - 1
order = []
for m in range(N // 2): order += [2 * m + 1, 2 * m]
fac = S.cyclic(order); A = S.analyse(fac)
U = A['U']; Uf = sum(1 for F in A['iota'] if (lambda ij: ij[0] >= 3 and ij[1] <= n - 2 and ij[1] - ij[0] >= 5)(S.H[F]))
print(f'N {N} k {k} k^2 {k*k} facets {len(fac)} U {U} (2k^2-2k+1 = {2*k*k-2*k+1}) U_free {Uf}', flush=True)
for w in what:
    t0 = time.time()
    if w == 'face': v = S.phi_face(A)
    elif w == 'fstar': v = phi_fam(S, A, FAMS['W4 + B4 end gap>=5'])
    elif w == 'gap5': v = phi_fam(S, A, FAMS['W4 + B4 gap>=5'])
    elif w == 'b4': v = phi_fam(S, A, FAMS['W4 + B4'])
    elif w == 'tri': v = phi_fam(S, A, FAMS['tri (all)'])
    print(f'  {w}: {v:.4f}   (k^2 = {k*k})  {time.time()-t0:.1f}s', flush=True)
