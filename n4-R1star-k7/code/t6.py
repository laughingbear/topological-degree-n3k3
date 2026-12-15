# P453 PH11: (V2) in the closed-polygon encoding. One rank-4 chirotope Y on labels 0..n and INF (= index N); no chi variables,
# no crossing selectors.  D2_l = delta_l(polygon 0..n,INF) + delta_l(same with INF reoriented)  (identities H2/H3/PH7).
# Query Vm(N): every l = 0..n-1 has D2_l >= n-1.  UNSAT <=> (V2) at N.   Positive control: >= n-2 is SAT, model rechecked
# against the direct definition of D2 (own library, crossing rule).
import sys, time
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from itertools import combinations
from p453lib import *
from t2 import Enc2
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
LOG = open(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/logs/t6.log', 'a')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.write(s + '\n'); LOG.flush()

class EncP(Enc2):
    """rank-4 chirotope on N+1 elements 0..N (N = INF). Normalisation: Y(0,1,2,INF) = + (chi(012) = +)."""
    def __init__(self, N):
        self.N = N; self.M = N + 1; self.nv = 0; self.cl = []
        self.tv = {}
        self.xv = [{S: self.new() for S in combinations(range(N + 1), 4)}]
        self.cl.append([self.xv[0][(0, 1, 2, N)]])
        for rel in gp_relations(tuple(range(N + 1)), 4):
            self._gp([(sg, self.xv[0][A], self.xv[0][B]) for sg, A, B in rel])
        self._cs = {}; self._pq = {}
    def mlits2(self, t, flip):
        """(pos,neg) for m5(t) in Y (flip=False) or in Y with INF reoriented (flip=True)."""
        key = ('m', flip, t)
        if key in self._pq: return self._pq[key]
        if len(set(t)) < 5:
            z = self.new(); self.cl.append([-z]); self._pq[key] = (z, z); return z, z
        F = tuple(sorted(t)); INF = self.N
        L = []
        for k in range(5):
            S = F[:k] + F[k + 1:]
            sg = (1 if k % 2 == 0 else -1) * (-1 if (flip and INF in S) else 1)
            L.append(sg * self.xv[0][S])
        A = self.new(); Bv = self.new()
        for l in L:
            self.cl.append([-A, l]); self.cl.append([-Bv, -l])
        self.cl.append([A] + [-l for l in L]); self.cl.append([Bv] + L)
        r = (A, Bv) if psign(t) > 0 else (Bv, A)
        self._pq[key] = r
        return r
    def d2_terms(self, l):
        """terms of delta_l in both polygons; polygon cyclic order 0,1,..,n,INF; ear deletes l, l+1 (0 <= l <= n-1)."""
        V = self.N + 1; md = lambda x: x % V
        T1 = (md(l - 1), md(l), md(l + 1)); T2 = (md(l - 1), md(l + 1), md(l + 2))
        terms = []
        for i in range(V):
            if (i - l) % V in (0, 1, 2): continue
            f = (md(i - 1), md(i))
            for flip in (False, True):
                terms.append(self.mlits2(T1 + f, flip)); terms.append(self.mlits2(T2 + f, flip))
        return terms

def decode(e, mdl):
    N = e.N; ms = set(x for x in mdl if x > 0)
    Y = {S: (1 if v in ms else -1) for S, v in e.xv[0].items()}
    chi = {S[:3]: v for S, v in Y.items() if S[3] == N}
    X = {S: v for S, v in Y.items() if S[3] != N}
    return chi, X

if __name__ == '__main__':
    log('=== t6.py', sys.argv[1:], time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime()))
    for N in [int(x) for x in sys.argv[1:]]:
        n = N - 1
        for thr, name in ((n - 2, 'positive control (all D2 >= n-2)'), (n - 1, 'query Vm (all D2 >= n-1)')):
            t0 = time.time(); e = EncP(N)
            for l in range(n):
                e.sum_ge(e.d2_terms(l), thr)
            tb = time.time() - t0; t0 = time.time()
            with Solver(name='cadical153', bootstrap_with=e.cl) as s:
                ok = s.solve(); mdl = s.get_model() if ok else None
            msg = ''
            if ok:
                chi, X = decode(e, mdl)
                assert is_chirotope(chi, tuple(range(N)), 3) and lifting_ok(chi, X, N)
                d = D2(chi, X, n); assert min(d) >= thr, d
                # exact check of the closed-polygon formula on this model
                Yp = dict(X); Ym = dict(X)
                for t3, v in chi.items():
                    Yp[t3 + (N,)] = v; Ym[t3 + (N,)] = -v
                V = N + 1
                for l in range(n):
                    T1 = ((l - 1) % V, l, l + 1); T2 = ((l - 1) % V, l + 1, (l + 2) % V); tot = 0
                    for i in range(V):
                        if (i - l) % V in (0, 1, 2): continue
                        f = ((i - 1) % V, i)
                        for Y in (Yp, Ym):
                            tot += m5(Y, T1 + f) + m5(Y, T2 + f)
                    assert tot == d[l], (l, tot, d[l])
                msg = f' model D2={d} (direct recount)'
            log(f'N={N}: {name}: SAT={ok}  vars={e.nv} clauses={len(e.cl)} build {tb:.0f}s solve {time.time()-t0:.1f}s{msg}')
