
# tchain.py -- Fable 5.2, 2026-12-03. Independent encoder for the transfer relaxation of rule E's second unit.
# Shares no code with refenc.py. Conventions (from refenc.py's header and the records):
#   chi: sign function on 4-subsets of Z_V; an ordered tuple has sign (permutation sign) * chi(sorted tuple);
#   twist chi^N(T) = chi(T) * (-1)^{|T & N|}; fans: 0 with N = {}, 1 with N = {0}, t with N = {0,1}; fan side +1.
#   Slot j of fan u (edge (j, j+1), j = u+2 .. u-3), all tuples ORDERED as written, labels mod V:
#     g  = (u-1, u, j, j+1)     h  = (u+1, u, j, j+1)     r0 = (u-1, u, u+1, j)     r1 = (u-1, u, u+1, j+1)
#     value +1 iff g > 0, h < 0, r0 > 0, r1 < 0;  value -1 iff all four reversed;  else 0.      (all in chi^N)
#   (R) on a 5-set Q = q0<..<q4: the five numbers (-1)^i chi(Q - q_i) are not all equal.
#   GP on (six-set, pair s), rest a<b<c<d: chi(s,a,b)chi(s,c,d), -chi(s,a,c)chi(s,b,d), chi(s,a,d)chi(s,b,c) are not all equal.
import itertools
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def tsign(T):
    s = 1
    for a in range(len(T)):
        for b in range(a + 1, len(T)):
            if T[a] > T[b]: s = -s
    return s

def twistN(u, t):
    return {0: (), 1: (0,), t: (0, 1)}[u]

def slot_tuples(V, u, j):
    m = lambda x: x % V
    return ((m(u-1), m(u), m(j), m(j+1)), (m(u+1), m(u), m(j), m(j+1)), (m(u-1), m(u), m(u+1), m(j)), (m(u-1), m(u), m(u+1), m(j+1)))

def fan_steps(V, u): return [(u + i) % V for i in range(2, V - 2)]

class Enc:
    def __init__(self, V, t):
        self.V, self.t = V, t; self.U = (0, 1, t); self.b = (V - 3) // 2
        self.F7 = sorted({V - 1, 0, 1, 2, t - 1, t, t + 1}); assert len(self.F7) == 7
        self.vid = {}; self.nv = 0; self.cl = []; self.done5 = set(); self.done6 = set(); self.slots = {}
    def new(self): self.nv += 1; return self.nv
    def var(self, S):
        S = tuple(sorted(S)); assert len(set(S)) == 4
        if S not in self.vid: self.vid[S] = self.new()
        return self.vid[S]
    def lit(self, T, N=()):
        s = tsign(T) * (-1) ** len(set(T) & set(N)); return s * self.var(T)
    def add_R(self, Q):
        Q = tuple(sorted(Q)); L = [(-1) ** i * self.lit(Q[:i] + Q[i+1:]) for i in range(5)]
        self.cl += [L, [-x for x in L]]
    def add_GP(self, six, pair):
        s = tuple(sorted(pair)); a, b, c, d = sorted(k for k in six if k not in s)
        X = [self.lit(s + p) for p in ((a, b), (c, d), (a, c), (b, d), (a, d), (b, c))]
        for v in itertools.product((1, -1), repeat=6):
            if v[0] * v[1] == -v[2] * v[3] == v[4] * v[5]: self.cl.append([-vi * x for vi, x in zip(v, X)])
    def relations(self, P):
        """kept relations inside the point set P: (R) on 5-sets meeting U, GP with pair meeting U"""
        P = sorted(set(P)); Us = set(self.U)
        for Q in itertools.combinations(P, 5):
            if Q in self.done5 or not set(Q) & Us: continue
            self.done5.add(Q); self.add_R(Q)
        for six in itertools.combinations(P, 6):
            if six in self.done6: continue
            self.done6.add(six)
            for pr in itertools.combinations(six, 2):
                if set(pr) & Us: self.add_GP(six, pr)
    def slot(self, u, j):
        """(p, m): p <-> value +1, m <-> value -1 (full equivalences)"""
        key = (u, j % self.V)
        if key in self.slots: return self.slots[key]
        N = twistN(u, self.t); g, h, r0, r1 = [self.lit(T, N) for T in slot_tuples(self.V, u, j)]
        p, m = self.new(), self.new(); A = [g, -h, r0, -r1]
        self.cl += [[-p, a] for a in A] + [[p] + [-a for a in A]] + [[-m, -a] for a in A] + [[m] + A]
        self.slots[key] = (p, m); return p, m
    def rowlit(self, u, i):
        V = self.V; return self.lit(((u-1) % V, u % V, (u+1) % V, i % V), twistN(u, self.t))
    def tstep_index(self, j): return (j - self.t - 2) % self.V          # 0 .. 2b-2 for t's slots
    def T_row(self, i):
        """Lemma T: R'_t(i) = + iff (i - t - 2) mod V is even, for i = t+2 .. t-2"""
        k = (i - self.t - 2) % self.V; assert k <= 2 * self.b - 1
        self.cl.append([self.rowlit(self.t, i) * (1 if k % 2 == 0 else -1)])
    def T_step(self, j):
        """Lemma T at t's slot j: descent step (index even): slot = +1; ascent step: row signs and slot != -1"""
        k = self.tstep_index(j); assert k <= 2 * self.b - 2
        p, m = self.slot(self.t, j); self.T_row(j); self.T_row(j + 1)
        self.cl.append([p] if k % 2 == 0 else [-m])
        return 'D' if k % 2 == 0 else 'A'

def transfer(V, t, tmode='steps'):
    """the transfer relaxation; tmode 'steps' = Lemma-T per-step conditions, 'card' = cardinality demand w_t >= b"""
    E = Enc(V, t)
    for j in range(V): E.relations(set(E.F7) | {j, (j + 1) % V})
    if tmode == 'steps':
        for j in fan_steps(V, t): E.T_step(j)
    else:
        L = []
        for j in fan_steps(V, t): p, m = E.slot(t, j); L += [p, -m]
        c = CardEnc.atleast(lits=L, bound=E.b + len(L) // 2, top_id=E.nv, encoding=EncType.seqcounter); E.nv = max(E.nv, c.nv); E.cl += c.clauses
    pair = [(0, j) for j in fan_steps(V, 0)] + [(1, j) for j in fan_steps(V, 1)]
    return E, pair

def atleast(E, terms, K):
    """clauses for sum of slot values over terms >= K (returns extra clauses, new top id)"""
    L = []
    for (u, j) in terms: p, m = E.slot(u, j); L += [p, -m]
    c = CardEnc.atleast(lits=L, bound=K + len(terms), top_id=E.nv, encoding=EncType.seqcounter)
    return c.clauses, max(E.nv, c.nv)

def sat(clauses, names=('cadical195',), assumptions=()):
    res = {}
    for nm in names:
        with Solver(name=nm, bootstrap_with=clauses) as S: res[nm] = S.solve(assumptions=list(assumptions))
    assert len(set(res.values())) == 1, res
    return res[names[0]]

def transfer_max(V, t, tmode='steps', names=('cadical195',)):
    E, pair = transfer(V, t, tmode); base = list(E.cl)
    if not sat(base, names): return None
    K = 2 * E.b
    while True:
        extra, _ = atleast(E, pair, K)
        if sat(E.cl + extra, names): return K
        K -= 1
