# P453 T2 (local rules for mu), T4 (slack averaging) and labelled post-hoc queries. All by SAT with chi and the lifting free.
import sys, time, json
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from itertools import combinations, product
from p453lib import *
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

LOG = open(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/logs/t2.log', 'a')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.write(s + '\n'); LOG.flush()

class Enc2(Enc):
    def mlits(self, t, j=0):
        """(pos, neg) variables: m5(t) = +1 / -1."""
        key = ('m', j, t)
        if key in self._pq: return self._pq[key]
        if len(set(t)) < 5:
            z = self.new(); self.cl.append([-z]); self._pq[key] = (z, z); return z, z
        F = tuple(sorted(t))
        L = [(1 if k % 2 == 0 else -1) * self.xv[j][F[:k] + F[k + 1:]] for k in range(5)]
        A = self.new(); Bv = self.new()
        for l in L:
            self.cl.append([-A, l]); self.cl.append([-Bv, -l])
        self.cl.append([A] + [-l for l in L]); self.cl.append([Bv] + L)
        r = (A, Bv) if psign(t) > 0 else (Bv, A)
        self._pq[key] = r
        return r
    def mu_terms(self, l, i, N, cyclic=False):
        """list of (pos,neg) for m(T1; e_i), m(T2; e_i); labels mod N if cyclic."""
        md = (lambda x: x % N) if cyclic else (lambda x: x)
        T1 = (md(l - 1), md(l), md(l + 1)); T2 = (md(l - 1), md(l + 1), md(l + 2))
        f = (md(i - 1), md(i))
        return [self.mlits(T1 + f), self.mlits(T2 + f)]
    def sum_ge(self, terms, k):
        """sum over (pos,neg) of (pos - neg) >= k."""
        lits = []
        for p, q in terms:
            lits += [p, -q]
        need = k + len(terms)
        if need <= 0: return
        if need > len(lits): self.cl.append([]); return
        cnf = CardEnc.atleast(lits=lits, bound=need, top_id=self.nv, encoding=EncType.totalizer)
        self.nv = max(self.nv, cnf.nv); self.cl += cnf.clauses

def delta_terms(e, l, N, cyclic):
    n = N - 1
    terms = []
    rng = range(N) if cyclic else range(1, n + 1)      # cyclic: edge i = (i-1, i) mod N, i = 0 is the closing edge (n,0)
    for i in rng:
        if (i - l) % N in (0, 1, 2) if cyclic else i in (l, l + 1, l + 2): continue
        terms += e.mu_terms(l, i, N, cyclic)
    return terms

def check_model(e, mdl, N, what):
    chi, Xs = e.decode(mdl)
    assert is_chirotope(chi, tuple(range(N)), 3) and lifting_ok(chi, Xs[0], N), 'model fails direct GP check'
    return chi, Xs[0]

def run_A():
    log('--- A (T2a/T2b): window l=1, T1=(0,1,2), T2=(0,2,3), consecutive far edges f=(4,5), f2=(5,6), N=7 labels')
    N = 7
    res = {}
    for a, b in product((-1, 0, 1), repeat=2):
        e = Enc2(N)
        for (i, v) in ((5, a), (6, b)):
            (p1, q1), (p2, q2) = e.mu_terms(1, i, N)
            # mu = m1 + m2 = v
            e.sum_ge([(p1, q1), (p2, q2)], v); e.sum_ge([(q1, p1), (q2, p2)], -v)
        ok, mdl = e.solve()
        if ok: check_model(e, mdl, N, 'A')
        res[(a, b)] = ok
    log('    achievable (mu(f), mu(f2)):', {k: v for k, v in res.items()})
    for v in (2, -2):
        e = Enc2(N); t = e.mu_terms(1, 5, N); e.sum_ge(t, v) if v > 0 else e.sum_ge([(q, p) for p, q in t], -v)
        log(f'    mu(f) = {v} possible: {e.solve()[0]}')
    # same triangle, consecutive edges both +1 (alternation says no)
    e = Enc2(N)
    for i in (5, 6):
        p, q = e.mlits((0, 1, 2, i - 1, i)); e.cl.append([p])
    log('    m(T1,f) = m(T1,f2) = +1 possible (alternation predicts False):', e.solve()[0])

def run_B(Ns):
    for N in Ns:
        n = N - 1
        out = {}
        for l in range(1, n - 1):
            k = 0
            while True:
                e = Enc2(N); e.sum_ge(delta_terms(e, l, N, False), k + 1)
                ok, mdl = e.solve()
                if not ok: break
                check_model(e, mdl, N, 'B'); k += 1
            out[l] = k
        log(f'--- B: N={N}: max over all (chi, lifting) of delta_l (open path), l=1..n-2: {out}   ((n-3)/2 = {(n-3)/2})')

def run_C(Ns):
    for N in Ns:
        n = N - 1
        e = Enc(N)
        for l in range(1, n - 1):
            e.lin_ge(0, d2_coef(n, l), n - 1)
        t0 = time.time(); ok, mdl = e.solve()
        msg = ''
        if ok:
            chi, X = check_model(e, mdl, N, 'C'); msg = f' mask={hex(chi_to_mask(chi, N))} D2={D2(chi, X, n)}'
        log(f'--- C: N={N}: interior-only query (D2_l >= n-1 for l=1..n-2): SAT={ok} {time.time()-t0:.1f}s{msg}')

def run_D(Ns):
    for N in Ns:
        n = N - 1
        coef = {}
        for l in range(n):
            d2_coef(n, l, coef)
        k = n * (n - 2); best = None; t0 = time.time()
        while True:
            e = Enc(N); e.lin_ge(0, coef, k + 1)
            ok, mdl = e.solve()
            if not ok: break
            chi, X = check_model(e, mdl, N, 'D'); d = D2(chi, X, n); k = sum(d); best = (hex(chi_to_mask(chi, N)), d)
        log(f'--- D (T4): N={N}: max sum_l D2_l = {k}; n(n-2) = {n*(n-2)}; n(n-1)-1 = {n*(n-1)-1}; slack form holds: {k <= n*(n-1)-1}; example {best}; {time.time()-t0:.1f}s')

def run_E(Ns):
    for N in Ns:
        thr = (N - 2) // 2
        e = Enc2(N)
        for l in range(N):
            e.sum_ge(delta_terms(e, l, N, True), thr + 1)
        t0 = time.time(); ok, mdl = e.solve()
        log(f'--- E (PH2): N={N}: closed polygon, all cyclic ears delta^c_l >= floor((N-2)/2)+1 = {thr+1}: SAT={ok} {time.time()-t0:.1f}s')
        if ok:
            chi, X = check_model(e, mdl, N, 'E')
            log('     ', hex(chi_to_mask(chi, N)), [sum((1 if p in set(x for x in mdl if x > 0) else 0) - (1 if q in set(x for x in mdl if x > 0) else 0) for p, q in delta_terms(e, l, N, True)) for l in range(N)])

if __name__ == '__main__':
    log('=== t2.py', sys.argv[1:], time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime()))
    what = sys.argv[1]; Ns = [int(x) for x in sys.argv[2:]]
    {'A': lambda: run_A(), 'B': lambda: run_B(Ns), 'C': lambda: run_C(Ns), 'D': lambda: run_D(Ns), 'E': lambda: run_E(Ns)}[what]()
