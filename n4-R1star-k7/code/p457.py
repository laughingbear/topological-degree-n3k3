
# P457 (Opus): direct QB query with lemma clauses vs V2, closed-polygon encoder EncP (Fable, p455/t6.py).
import sys, time, json
from itertools import combinations
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from t6 import EncP, decode
from p453lib import *
from pysat.solvers import Solver
WD = __import__('os').path.dirname(__import__('os').path.abspath(__file__))

class EncQ(EncP):
    def cross_lit(self, a, b, c, d):
        key = ('c', a, b, c, d)
        if key in self._cs: return self._cs[key]
        N = self.N; v = lambda t: self.xv[0][tuple(sorted(t)) + (N,)]
        L = [v((b, c, d)), -v((a, c, d)), v((a, b, d)), -v((a, b, c))]
        A = self.new(); Bv = self.new(); C = self.new()
        for l in L:
            self.cl.append([-A, l]); self.cl.append([-Bv, -l])
        self.cl.append([A] + [-l for l in L]); self.cl.append([Bv] + L)
        self.cl += [[-C, A, Bv], [C, -A], [C, -Bv]]
        self._cs[key] = C; return C
    def term(self, a, b, c, d):
        key = ('t', a, b, c, d)
        if key in self._cs: return self._cs[key]
        C = self.cross_lit(a, b, c, d); y = self.xv[0][(a, b, c, d)]
        p = self.new(); q = self.new()
        self.cl += [[-p, C], [-p, y], [p, -C, -y], [-q, C], [-q, -y], [q, -C, y]]
        self._cs[key] = (p, q); return (p, q)
    def path_terms(self, vs):
        out = []
        for i in range(1, len(vs)):
            for j in range(i + 2, len(vs)):
                out.append(self.term(vs[i-1], vs[i], vs[j-1], vs[j]))
        return out
    def path_le(self, vs, k):
        self.sum_ge([(q, p) for p, q in self.path_terms(vs)], -k)

def build(N, var, K):
    n = N - 1; e = EncQ(N); full = list(range(n + 1))
    if var == 'V2':
        for l in range(n): e.sum_ge(e.d2_terms(l), K - Bn(n) + n - 2)
        return e
    e.sum_ge(e.path_terms(full), K)
    Bm = Bn(n - 2)
    for l in range(n):
        e.path_le([v for v in full if v not in (l, l + 1)], Bm)
        if var in ('QBL', 'QBA'): e.sum_ge(e.d2_terms(l), K - Bm)
    if var == 'QBA':
        for u, w in combinations(full, 2):
            if w == u + 1: continue
            e.path_le([v for v in full if v not in (u, w)], Bm)
    return e

def run(N, var, pos, log):
    n = N - 1; K = Bn(n) if pos else Bn(n) + 1
    t0 = time.time(); e = build(N, var, K); tb = time.time() - t0; t0 = time.time()
    with Solver(name='cadical153', bootstrap_with=e.cl) as s:
        ok = s.solve(); mdl = s.get_model() if ok else None
    ts = time.time() - t0; msg = ''
    if ok:
        chi, X = decode(e, mdl)
        assert is_chirotope(chi, tuple(range(N)), 3) and lifting_ok(chi, X, N)
        full = list(range(n + 1)); xp = Xpath(chi, X, full); d = D2(chi, X, n)
        subs = [Xpath(chi, X, [v for v in full if v not in (l, l + 1)]) for l in range(n)]
        if var == 'V2': assert min(d) >= K - Bn(n) + n - 2
        else:
            assert xp >= K and max(subs) <= Bn(n - 2), (xp, subs)
            if var != 'QB0': assert min(d) >= K - Bn(n - 2)
        msg = f' X={xp} minD2={min(d)} maxsub={max(subs)} (recounted)'
    rec = dict(N=N, var=var, kind='pos' if pos else 'query', K=K, sat=ok, vars=e.nv, clauses=len(e.cl), build_s=round(tb,1), solve_s=round(ts,1))
    line = json.dumps(rec) + msg
    print(line, flush=True); log.write(line + '\n'); log.flush()

if __name__ == '__main__':
    N = int(sys.argv[1]); vars_ = sys.argv[2].split(','); mode = sys.argv[3]
    with open(WD + f'/logs/p457_N{N}_{"_".join(vars_)}_{mode}.log', 'a') as log:
        log.write('=== ' + time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime()) + ' ' + ' '.join(sys.argv[1:]) + '\n')
        for var in vars_:
            if mode in ('both', 'pos'): run(N, var, True, log)
            if mode in ('both', 'query'): run(N, var, False, log)
