"""P384 diagnosis: for each realised kill, compare an exact optimal labelling (census378.game_milp) with U0's labelling (tau = 0, best mu):
which tau are 1, which faces change cost, and the face types along the tau = 1 facets.
usage: python3 diag384.py KILLS.json LOG"""
import sys, os, json, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import route384 as R
W = R.W; I = R.I
sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import census378 as C, greedy379 as Gr, count380 as K
kf, logf = sys.argv[1], sys.argv[2]
log = open(logf, 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()
P('# command: python3 ' + ' '.join(sys.argv))
D = json.load(open(kf)); pat = collections.Counter()
for r in D['rows']:
    if not r.get('realised'): continue
    N = r['N']; tix = W.tix_of(N); vec = W.chi_vec_from_coords(np.array(r['coords']), tix)
    chi = W.FastChi(N, vec, tix); G = I.build(chi); G['chi'] = chi; k = G['k']; A = I.abstract(G)
    g = Gr.Game(A, k); lab0 = g.mu_opt({l: 0 for l in g.taus})
    gm, lab, fc = C.game_milp(A, k)
    on = [Q for Q in g.taus if lab.get(Q, 0)]
    ch = {f: (int(g.fcost(f, lab0)), int(fc[f])) for f in A if g.fcost(f, lab0) != fc[f]}
    desc = []
    for Q in on:
        fs = g.touch[Q]
        desc.append('+'.join('%s%s' % (K.ftype(A, f), A[f].get('st', A[f].get('s'))) for f in fs) + ':' + '/'.join(n for f in fs for n, q in A[f]['ports'].items() if q == Q))
    P('U0 %d game %s; tau=1 facets: %s' % (g.total(lab0), gm, desc))
    P('   face cost changes (U0 -> opt): %s' % {('%s%s' % (K.ftype(A, f), A[f].get('st', A[f].get('s')))): v for f, v in ch.items()})
    P('   mu changes: %s' % {l[1]: (lab0.get(l), lab.get(l)) for l in g.mus if lab0.get(l) != lab.get(l)})
    pat[tuple(sorted(K.ftype(A, f) for Q in on for f in g.touch[Q]))] += 1
P('patterns of faces touched by tau = 1:', pat.most_common())
