"""P416 kill follow-up (NOTE 2, 16:55 PT): on candidate paths with Phi_H > k^2, compute Phi_H (independent code), Phi_edge, Phi_OM and exact Phi_true.
usage: python p416/kill416.py   (cwd work/)"""
import sys, os, json, time, itertools, random
W = os.getcwd()
sys.path.insert(0, os.path.join(W, 'p413')); sys.path.insert(0, os.path.join(W, 'p406', 'ref15', 'referee-batch15-2026-12-12', 'code'))
from edgecore import structure, phi_edge
from fractions import Fraction as Fr
L = open('p416/out/kill416.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); L.write(s + '\n'); L.flush()
log('# command: python p416/kill416.py   (cwd work/)')
# P415 code (independent cell construction + MILP with integer recheck)
s415 = open('p415/h415.py').read().split('out = []')[0]
sys.argv = ['p415/h415.py', 'kill416_h415', 'none']; ns15 = {'__file__': os.path.join(W, 'p415', 'h415.py')}; exec(compile(s415, 'h415', 'exec'), ns15)
# P414 code (5-set tables + Phi_OM)
s414 = open('p414/om414.py').read().split('out = []\ndef run')[0]
sys.argv = ['p414/om414.py', 'kill416', 'kill416']; ns14 = {'__file__': os.path.join(W, 'p414', 'om414.py')}; exec(compile(s414, 'om414', 'exec'), ns14)
from lib15 import Flip, chirotope, check_4d
V = [json.loads(l) for l in open('p416/out/h416_B1_results.jsonl') if 'VIOLATION' in l]
pick = [0, len(V) // 4, len(V) // 2, 3 * len(V) // 4, len(V) - 1]
json.dump([V[i] for i in pick], open('p416/out/kill416_candidates.json', 'w'))
log('candidates %d; picked indices %s (saved to p416/out/kill416_candidates.json)' % (len(V), pick))
for i in pick:
    t0 = time.time(); g = V[i]['g']; G = [tuple(Fr(int(x)) for x in row) for row in g]; k = 4; K2 = 16
    H, cl = ns15['cells'](G); vH, _ = ns15['solve'](H, cl)
    pos, H2, cycles = structure(G); assert set(H2) == set(H)
    allio = all(sum(H[c[t]] != H[c[(t + 1) % len(c)]] for t in range(len(c))) <= 2 for c in cl)
    ve, st, ub = phi_edge(pos, H2, cycles, 600)
    circ, D, tabs = ns14['setup'](G); vo, sto, ubo, so = ns14['phi_om'](G, circ, D, tabs, H2, 600)
    chirotope(G); F = Flip(G); X0, h0, _ = F.milp_lower(tlimit=60); r = F.exact_phi(maxit=3000, seed_h=h0)
    if r.get('exact'):
        fmax = (F.U - (r['phi'] + 2)) // 2; ok, _ = F.verify_cuts_exact(F.certlist, fmax) if fmax >= 0 else (True, 0); x4, _ = check_4d(G, r['h']); pt = r['phi']
    else: ok, x4, pt = None, None, None
    log('candidate #%d: U %d | Phi_H (P415 code) %d | eta = iota allowed by all %d cells: %s | Phi_edge %s (status %s, ub %s) | Phi_OM %s (status %s) | exact Phi_true %s (verified %s, R^4 %s) | k^2 %d | %.0f s'
        % (i, len(H), vH, len(cl), allio, ve, st, ('%.2f' % ub) if ub is not None else 'n/a', vo, sto, pt, ok, x4, K2, time.time() - t0))
    if i == pick[0]:
        log('  cells (crossing pairs in cyclic order, with iota): ' + '; '.join('[' + ' '.join('%s%s' % (''.join(map(str, S)), '+' if H[S] > 0 else '-') for S in c) + ']' for c in cl))
log('done')
