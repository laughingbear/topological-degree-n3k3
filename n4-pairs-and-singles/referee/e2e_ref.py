"""Referee's own end-to-end check: max over ALL sign functions of the average, over the pair-together orderings, of the
Lemma M ordering sum, for U = singles + adjacent pairs with gaps >= 4.  Own encoding (lemmam/gadgets literals), own (R)
and GP clauses from the definitions, relations only on the union of every two pair windows (Lemma 12.2's hypothesis).
Reports: can the average exceed f_b(h) - k ?  is f_b(h) - k attained ?
usage: python3 e2e_ref.py V "pieces" rel   e.g.  python3 e2e_ref.py 17 "((0,),(5,6),(11,))" 0
"""
import sys, itertools, time, ast
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
from gadgets import slot_lits, win
from lemmam import perm_sign

def orderings(pieces):
    for po in itertools.permutations(pieces):
        for ints in itertools.product(*[list(itertools.permutations(p)) for p in po]):
            yield tuple(x for p in ints for x in p)

class CNF:
    def __init__(self, V):
        self.V = V; self.var = {}; self.cl = []; self.n = 0
    def x(self, S):
        if S not in self.var: self.n += 1; self.var[S] = self.n
        return self.var[S]
    def lit(self, S, s): return self.x(S) * s
    def br(self, T):            # literal for 'bracket [T] > 0' in chi (no twist)
        T = tuple(t % self.V for t in T); return self.lit(tuple(sorted(T)), perm_sign(T))
    def R(self, Q):             # (-1)^i chi(Q \ Q_i) not all equal
        Q = sorted(Q); ls = [(-1) ** i * self.br(tuple(q for q in Q if q != Q[i])) for i in range(5)]
        self.cl.append(ls); self.cl.append([-l for l in ls])
    def GP(self, six):          # three-term GP: {[abcd][abef], -[abce][abdf], [abcf][abde]} not all equal
        six = sorted(six)
        for ab in itertools.combinations(six, 2):
            a, b = ab; c, d, e, f = [t for t in six if t not in ab]
            L = [self.br((a, b, c, d)), self.br((a, b, e, f)), self.br((a, b, c, e)), self.br((a, b, d, f)), self.br((a, b, c, f)), self.br((a, b, d, e))]
            for bits in itertools.product((1, -1), repeat=6):
                t = (bits[0] * bits[1], -bits[2] * bits[3], bits[4] * bits[5])
                if t[0] == t[1] == t[2]:
                    self.cl.append([-b_ * l for b_, l in zip(bits, L)])      # forbid this sign pattern
    def slot(self, y, j, N):
        quad = [self.lit(S, s) for (S, s) in slot_lits(y, j, N, self.V)]
        self.n += 1; p = self.n; self.n += 1; m = self.n
        self.cl += [[-p, l] for l in quad] + [[p] + [-l for l in quad]]
        self.cl += [[-m, -l] for l in quad] + [[m] + quad]
        return p, m

def run(V, pieces, rel, solver=Cadical153):
    E = CNF(V); pairs = [p for p in pieces if len(p) == 2]
    if rel:
        d5 = set(); d6 = set()
        for A, B in itertools.combinations(pairs, 2):
            W = sorted(set(win(A, V)) | set(win(B, V)))
            for Q in itertools.combinations(W, 5):
                if Q not in d5: d5.add(Q); E.R(Q)
            for Q in itertools.combinations(W, 6):
                if Q not in d6: d6.add(Q); E.GP(Q)
    ords = list(orderings(pieces)); lits = []; nm = 0
    for o in ords:
        for i, u in enumerate(o):
            N = tuple(sorted(o[:i]))
            for d in range(2, V - 2):
                p, m = E.slot(u, (u + d) % V, N); lits += [p, -m]; nm += 1
    b = (V - 3) // 2; h = sum(len(p) for p in pieces); k = len(pairs); f = h * b - h * (h - 1) // 2
    target = len(ords) * (f - k)
    def sat(K):
        cnf = CardEnc.atleast(lits=lits, bound=K + nm, top_id=E.n, encoding=EncType.totalizer)
        S = solver(bootstrap_with=E.cl + cnf.clauses); r = S.solve(); S.delete(); return r
    t = time.time(); above = sat(target + 1); t1 = time.time() - t
    t = time.time(); at = sat(target); t2 = time.time() - t
    return len(ords), f, k, target, above, at, t1, t2

if __name__ == '__main__':
    V = int(sys.argv[1]); pieces = ast.literal_eval(sys.argv[2]); rel = bool(int(sys.argv[3]))
    no, f, k, T, ab, at, t1, t2 = run(V, pieces, rel)
    print(f'V={V} pieces={pieces} relations(pair windows)={rel}: orderings {no}, f_b(h) = {f}, k = {k}, target f-k = {f-k}; '
          f'average > f-k possible: {ab} ({t1:.0f}s); average = f-k attainable: {at} ({t2:.0f}s)', flush=True)
