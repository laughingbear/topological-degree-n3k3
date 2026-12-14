"""P401 wrap-up: re-verify every stored hit with the reviewed game_dp (exact rational signs) and the parity LP.
usage: python p401/verify401.py OUT.log"""
import sys, os, json, glob
sys.path.insert(0, 'p399'); import chk399 as K
from fractions import Fraction as Fr
L = open(sys.argv[1], 'w')
def log(s): L.write(s + '\n'); print(s)
log('# command: python p401/verify401.py ' + ' '.join(sys.argv[1:]))
for hf in sorted(glob.glob('p401/out/*.hits.jsonl')):
    for line in open(hf):
        h = json.loads(line); G = [[Fr(float(v)) for v in p] for p in h['g']]; N = len(G); k = (N - 2) // 2
        vec = K.exact_vec(G, N); chi = K.W.FastChi(N, vec, K.C.tix(N)); Gd = K.I.build(chi); Gd['chi'] = chi; A = K.I.abstract(Gd)
        g = int(K.I.game_dp(A, k, K.W.BT, K.W.WT)); lp = K.I.parity_lp(Gd)
        log('%s: k %d N %d | logged game %s | reviewed game_dp (exact signs) %d | parity LP %.6f (k^2 = %d) | found at %.0f s' % (
            os.path.basename(hf).replace('.json.hits.jsonl', ''), k, N, h['v']['game'], g, lp, k * k, h['elapsed']))
L.close()
