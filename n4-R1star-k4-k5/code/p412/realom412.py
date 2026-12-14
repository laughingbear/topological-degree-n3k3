"""P412 PH4 follow-up: is the stored OM witness (all circuit signs sigma) of a (V1om) violation a height pattern?  LP (HiGHS, float):
sigma_Q * (dep_Q . h) >= 1 for all 4-sets Q.   usage (cwd math-lab/): python p412/realom412.py TAG omdel_json index pathjson pathindex"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core412 import *
from scipy.optimize import linprog
TAG = sys.argv[1]; L = open('p412/out/realom412_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p412/realom412.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
r = json.load(open(sys.argv[2]))[int(sys.argv[3])]; G = frG(json.load(open(sys.argv[4]))[int(sys.argv[5])]['g']); N = len(G)
sig = {tuple(map(int, s.split(','))): e for s, e in r['D1om_sigma'].items()}; A = []
for Q, s in sig.items():
    a, b, c, d = (G[x] for x in Q); dp = (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c)); row = [0.0] * N; mx = max(abs(float(x)) for x in dp)
    for l, cf in zip(Q, dp): row[l] = -s * float(cf) / mx
    A.append(row)
res = linprog(np.zeros(N), A_ub=np.array(A), b_ub=-np.ones(len(A)), bounds=[(None, None)] * N, method='highs')
log('%s: N %d, %d circuits; LP status %d (%s) -> the OM witness is %s' % (r['name'], N, len(sig), res.status, res.message.split('(')[0].strip(), 'a height pattern (re-check exactly!)' if res.status == 0 else 'NOT a height pattern (float LP, not an exact certificate)'))
