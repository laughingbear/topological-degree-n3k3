"""Referee's own pattern-level SAT encoder (independent of pat.py) for Theorem G.
Variables: one per 4-subset (sign of det in increasing order).  Ordered determinant = parity * variable; twist by N
multiplies by (-1)^{|T ∩ N|}.  Fan of y in C^(N) (apex y-1, direction -C_{y+1}): slot j covers iff
p_j = q_j = tau_{j+1} = -tau_j (Lemma M, twisted literals); contribution = p_j.
Checks for U = {-2,0,1,3}, 4S := Qy + Qx + 2 B3 + 2 B-2 (the four-ordering sum):
  (i)   4S >= 16b-19 UNSAT (part (a));  4S >= 16b-20 SAT (control)
  (ii)  4S >= 16b-20 & W1 not tot.cyclic & W2 not tot.cyclic: UNSAT for V>=9 (part (b)); SAT at V=7
  (iii) each window alone insufficient
  (iv)  4S >= 16b-20 forces (W1 all +) or (W2 all +): check that '4S>=16b-20 and not (W1 all+) and not (W2 all+)' is UNSAT
Also: the same with each of the four orderings required separately to be >= 4b-5 (stronger pattern demand).
"""
import itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

class Enc:
    def __init__(self, V):
        self.V = V
        self.var = {S: i + 1 for i, S in enumerate(itertools.combinations(range(V), 4))}
        self.n = len(self.var); self.cl = []
    def new(self):
        self.n += 1; return self.n
    def lit(self, T, N=()):
        V = self.V; T = [t % V for t in T]; N = set(k % V for k in N)
        s = 1
        for i in range(4):
            for j in range(i + 1, 4):
                if T[i] > T[j]: s = -s
        s *= (-1) ** len(set(T) & N)
        return s * self.var[tuple(sorted(T))]
    def fan(self, y, N):
        """returns (pos, neg): lists of indicator literals: slot covers with p=+1 / p=-1, for w_y(C^(N))."""
        V = self.V; y %= V; pos = []; neg = []
        for i in range(2, V - 2):
            j = (y + i) % V; j1 = (j + 1) % V
            p = self.lit((y - 1, y, j, j1), N); q = self.lit((y, y + 1, j, j1), N)
            tj = self.lit((y - 1, y, j, y + 1), N); tj1 = self.lit((y - 1, y, j1, y + 1), N)
            # cover+ : p & q & tj1 & -tj ; cover- : -p & -q & -tj1 & tj
            cp = self.new(); cm = self.new()
            for l in (p, q, tj1, -tj): self.cl.append([-cp, l])
            self.cl.append([cp, -p, -q, -tj1, tj])
            for l in (-p, -q, -tj1, tj): self.cl.append([-cm, l])
            self.cl.append([cm, p, q, tj1, -tj])
            pos.append(cp); neg.append(cm)
        return pos, neg
    def atleast(self, terms, K):
        """sum over terms (coef, pos, neg) of coef*(#pos - #neg) >= K"""
        lits = []; nneg = 0
        for c, pos, neg in terms:
            for _ in range(c):
                lits += pos + [-m for m in neg]; nneg += len(neg)
        bd = K + nneg
        if bd <= 0: return
        if bd > len(lits): self.cl.append([]); return
        cnf = CardEnc.atleast(lits=lits, bound=bd, top_id=self.n, encoding=EncType.totalizer)
        self.n = max(self.n, cnf.nv); self.cl += cnf.clauses
    def circuit(self, W):
        """Cramer coefficients of the 5 vectors W (in the given order) as literals: lambda_i = (-1)^i det(W without i)"""
        out = []
        for i in range(5):
            T = [W[t] for t in range(5) if t != i]
            out.append((-1) ** i * self.lit(T))
        return out
    def not_totally_cyclic(self, W):
        c = self.circuit(W); self.cl.append(list(c)); self.cl.append([-l for l in c])
    def not_all_plus(self, W):
        c = self.circuit(W); self.cl.append([-l for l in c])

def solve(V, K, extra=None, separate=False):
    e = Enc(V); m = lambda k: k % V
    y, x, z1, z2 = 0, 1, 3, m(-2); Z = [z1, z2]
    if not separate:
        terms = []
        for N in ([], [x], Z, [x] + Z): terms.append((1,) + e.fan(y, N))
        for N in ([], [y], Z, [y] + Z): terms.append((1,) + e.fan(x, N))
        for N in ([z2], [y, x]): terms.append((2,) + e.fan(z1, N))
        for N in ([], [y, x, z1]): terms.append((2,) + e.fan(z2, N))
        e.atleast(terms, K)
    else:
        for order in ([y, x, z1, z2], [x, y, z1, z2], [z2, z1, x, y], [z2, z1, y, x]):
            terms = [(1,) + e.fan(u, order[:i]) for i, u in enumerate(order)]
            e.atleast(terms, K)
    if extra: extra(e)
    s = Cadical153(bootstrap_with=e.cl); r = s.solve(); model = s.get_model() if r else None; s.delete()
    return r, model, e

if __name__ == '__main__':
    for V in [int(a) for a in sys.argv[1:]] or [7, 9, 11, 13, 15]:
        b = (V - 3) // 2; K = 16 * b - 20
        W1 = [0, 1, 2, 3, 4]; W2 = [-3, -2, -1, 0, 1]
        a, _, _ = solve(V, K); a2, _, _ = solve(V, K + 1)
        bb, _, _ = solve(V, K, lambda e: (e.not_totally_cyclic(W1), e.not_totally_cyclic(W2)))
        d1, _, _ = solve(V, K, lambda e: e.not_totally_cyclic(W1)); d2, _, _ = solve(V, K, lambda e: e.not_totally_cyclic(W2))
        plus, _, _ = solve(V, K, lambda e: (e.not_all_plus(W1), e.not_all_plus(W2)))
        sep, _, _ = solve(V, 4 * b - 5, separate=True); sep2, _, _ = solve(V, 4 * b - 4, separate=True)
        sepR, _, _ = solve(V, 4 * b - 5, lambda e: (e.not_totally_cyclic(W1), e.not_totally_cyclic(W2)), separate=True)
        print(f'V={V} b={b}: sum>=16b-20 {"SAT" if a else "UNSAT"}; sum>=16b-19 {"SAT" if a2 else "UNSAT"}; '
              f'sum>=16b-20 & neither window tot.cyclic: {"SAT" if bb else "UNSAT"}; W1 only {"SAT" if d1 else "UNSAT"}; W2 only {"SAT" if d2 else "UNSAT"}; '
              f'sum>=16b-20 & not(W1 all+) & not(W2 all+): {"SAT" if plus else "UNSAT"} | each ordering >= 4b-5: {"SAT" if sep else "UNSAT"}, '
              f'>= 4b-4: {"SAT" if sep2 else "UNSAT"}, each>=4b-5 & windows: {"SAT" if sepR else "UNSAT"}', flush=True)
