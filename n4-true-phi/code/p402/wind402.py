"""P402: winding w = -sum(iota) over crossing pairs, U, parities, game, parity LP on the game-+1 paths.
usage: python p402/wind402.py OUT.log"""
import sys, os, json, glob
sys.path.insert(0, 'p399'); import chk399 as K
from fractions import Fraction as Fr
L = open(sys.argv[1], 'w')
def log(s): L.write(s + '\n'); print(s)
log('# command: python p402/wind402.py ' + ' '.join(sys.argv[1:]))
paths = []
for hf in sorted(glob.glob('p401/out/*.hits.jsonl')):
    for line in open(hf):
        h = json.loads(line); paths.append((os.path.basename(hf).replace('.json.hits.jsonl', ''), [[Fr(float(v)) for v in p] for p in h['g']]))
d = json.load(open('p398/out/kill398_k6.json')); paths.append(('P398 k6 kill', [[Fr(v) for v in p] for p in d['g']]))
c = json.load(open('p399/in/kill_k9_game1_3dec.json'))['certs'][0]; paths.append(('batch14 k9 cert0', [[Fr(v) for v in p] for p in c['g']]))
for name, G in paths:
    N = len(G); k = (N - 2) // 2
    vec = K.exact_vec(G, N); chi = K.W.FastChi(N, vec, K.C.tix(N)); Gd = K.I.build(chi); Gd['chi'] = chi; A = K.I.abstract(Gd)
    game = int(K.I.game_dp(A, k, K.W.BT, K.W.WT)); lp = K.I.parity_lp(Gd)
    prs = K.pairs(G); U = len(prs); w = -sum(io for _, _, io in prs)
    log('%-18s k %2d | U %3d (%s) | k^2 %3d (%s) | winding w = %2d (%s) |w|<=k %s | U - k^2 = %d | game %d | parity LP %.3f' % (
        name, k, U, 'odd' if U % 2 else 'even', k * k, 'odd' if (k * k) % 2 else 'even', w, 'odd' if w % 2 else 'even',
        abs(w) <= k, U - k * k, game, lp))
L.close()
