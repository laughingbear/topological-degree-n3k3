"""Claim W.  Relaxation of 'W >= K at degree d':  section-2 clauses (GP, M_4(v)=d, link bound) plus
  (i)  M_3(v) - M_0(v) >= K - 5d  for every v      [S2+S3:  M_3 - M_0 = X - d = W - 5d]
  (ii) sum_v (M_4(v) - M_0(v)) >= K                [S1+S2:  = sum_v w_v, and sum_v w_v = W (identity checked in B)]
Controls: with the chirotope of a certificate (W = 36 on spheres 73, 943; W = 35 on 74) the query must be SAT exactly
for K <= W."""
import sys, json, time
sys.path.insert(0, '/home/claude/referee')
from lib import *
from sat import Enc
LINK = not (len(sys.argv) > 1 and sys.argv[1] == 'nolink')   # 'nolink': drop the link bound (item F)


class WEnc(Enc):
    def __init__(self, V, F, **kw):
        super().__init__(V, F, **kw)
        self.wloc = {}
        allpos, allneg = [], []
        for v in range(V):
            p3, n3 = self._signed_lits(v, 3)
            p0, n0 = self._signed_lits(v, 0)
            pos = p3 + n0; neg = n3 + p0            # M_3 - M_0
            self.wloc[v] = (self._totalizer(pos + [-l for l in neg]), len(neg))
            allpos += n0; allneg += p0              # - sum_v M_0(v)
        self.wglob = (self._totalizer(allpos + [-l for l in allneg]), len(allneg))

    def askW(self, d, K, same_sign=False, fixed_chi=None, use_i=True, use_ii=True):
        a = self.degree_assumps(d, LINK)
        if a is None:
            return 'unsat(trivial)'
        if use_i:
            for v in range(self.V):
                x = self.range_assumps(self.wloc[v], K - 5 * d, 10 ** 6)
                if x is None:
                    return 'unsat(trivial)'
                a += x
        if use_ii:
            x = self.range_assumps(self.wglob, K - self.V * d, 10 ** 6)
            if x is None:
                return 'unsat(trivial)'
            a += x
        if same_sign:
            a += [self.idx[G] * oG for G, oG in zip(self.F, self.o)]     # chi(G) = o_G  <=> s_G = +1
        if fixed_chi:
            a += fixed_chi
        self.build()
        r = self.s.solve(assumptions=a)
        return 'sat' if r is True else ('unsat' if r is False else 'unknown')


out = {}
t0 = time.time()
N10 = load('data/neighbourly_10.json')
# ---- controls
ctrl = []
for name, idx, W in (('sphere73_deg8_X4', 73, 36), ('sphere943_deg8_X4', 943, 36), ('sphere74_deg8_X3', 74, 35)):
    c = load('certificates/%s.json' % name)
    e = WEnc(10, norm(c['facets']))
    chi = e.chi_of_map(c['C'])
    ans = {K: e.askW(8, K, fixed_chi=chi) for K in range(30, 40)}
    ok = all((ans[K] == 'sat') == (K <= W) for K in ans)
    wrongdeg = e.askW(7, 30, fixed_chi=chi)
    ctrl.append({'cert': name, 'W_exact': W, 'answers': ans, 'ok': ok, 'wrong_degree_7': wrongdeg})
    print('control', name, 'W exact', W, 'SAT for K in', [K for K in ans if ans[K] == 'sat'], 'OK' if ok else 'FAILED', flush=True)
    if idx in (73, 943):
        res = {}
        T = min(sum(1 for G in e.F if v not in G) for v in range(10))
        res['W>=37, d=-T..T'] = {d: e.askW(d, 37) for d in range(-T - 1, T + 2)}
        res['W>=36, d=-T..T'] = {d: e.askW(d, 36) for d in range(-T - 1, T + 2)}
        for K in range(30, 38):
            res['same-sign W>=%d' % K] = {d: e.askW(d, K, same_sign=True) for d in range(0, T + 2)}
        out['sphere %d' % idx] = res
        print('sphere', idx, 'W>=37 SAT degrees:', [d for d, a in res['W>=37, d=-T..T'].items() if a == 'sat'],
              '| W>=36 SAT degrees:', [d for d, a in res['W>=36, d=-T..T'].items() if a == 'sat'])
        for K in range(30, 38):
            print('   same-sign W>=%d SAT degrees:' % K, [d for d, a in res['same-sign W>=%d' % K].items() if a == 'sat'])
    e.close()
out['controls'] = ctrl
# ---- W1: neighbourly spheres V<=9, K = F+1, all degrees
w1 = []
S = load('data/spheres.json')
lists = [(5, S['5'])] + [(V, load('data/neighbourly_%d.json' % V)) for V in range(6, 10)]
for V, L in lists:
    for i, F in enumerate(L):
        F = norm(F)
        e = WEnc(V, F)
        T = min(sum(1 for G in F if v not in G) for v in range(V))
        K = len(F) + 1
        ans = {d: e.askW(d, K) for d in range(-T - 1, T + 2)}
        ansF = {d: e.askW(d, K - 1) for d in range(-T - 1, T + 2)}
        e.close()
        w1.append({'V': V, 'i': i, 'F': len(F), 'W>=F+1': ans, 'W>=F': ansF})
    print('W1 V=%d: spheres %d, any SAT for W>=F+1: %s ; spheres where W>=F is SAT: %d' % (
        V, len(L), any(a == 'sat' for r in w1 if r['V'] == V for a in r['W>=F+1'].values()),
        sum(1 for r in w1 if r['V'] == V and 'sat' in r['W>=F'].values())), flush=True)
out['W1'] = w1
# ---- extra: W >= F+1 = 36 at V = 10 on all neighbourly spheres?  (which spheres allow it in the relaxation)
json.dump(out, open('/home/claude/referee/out_W_claims%s.json' % ('' if LINK else '_nolink'), 'w'), indent=1)
print('time %.0fs' % (time.time() - t0))
