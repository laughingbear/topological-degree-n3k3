# ref.py -- cold-review reference encoder (Claude Fable 5.2, 2026-12-04). Written from the definitions only; imports nothing from the
# package under review.  U = (0,1,4,5), ordering (0,1,4,5), fan side +1, transfer family T8.
# Differences from tp.py on purpose: permutation sign by cycle decomposition; GP clauses from the arithmetic condition
# t1 - t2 + t3 in {+3,-3}; cardinality by an own exact sequential counter (SAT backend) or by z3 pseudo-boolean constraints (z3 backend);
# every SAT answer is re-evaluated in plain Python (relations + slot values) before it is believed.
import itertools
from pysat.solvers import Solver

ORDER = (0, 1, 4, 5)
NAME = lambda V: {'ym': V-1, 'y': 0, 'x': 1, 'xp': 2, 'zm': 3, 'z': 4, 'w': 5, 'wp': 6}

def perm_sign(T):
    idx = sorted(range(len(T)), key=lambda i: T[i]); seen = [False]*len(T); s = 1
    for i in range(len(T)):
        if not seen[i]:
            L = 0; k = i
            while not seen[k]: seen[k] = True; k = idx[k]; L += 1
            if L % 2 == 0: s = -s
    return s

class Ref:
    def __init__(self, V):
        self.V = V; self.U = set(ORDER); self.n = 0; self.x = {}; self.cl = []
        self.F8 = frozenset([V-1, 0, 1, 2, 3, 4, 5, 6]); self.doneR = set(); self.doneG = set(); self.rels = []; self.slotdef = {}; self.slotvar = {}
    def new(self): self.n += 1; return self.n
    def chi(self, T):
        key = frozenset(T); assert len(key) == 4 and len(T) == 4
        if key not in self.x: self.x[key] = self.new()
        return perm_sign(T) * self.x[key]
    # ---- relations inside a point set P (only those meeting U, as T8 says)
    def relations(self, P):
        P = sorted(set(P))
        for Q in itertools.combinations(P, 5):
            if Q in self.doneR or not (set(Q) & self.U): continue
            self.doneR.add(Q)
            L = [(1 if i % 2 == 0 else -1) * self.chi(Q[:i] + Q[i+1:]) for i in range(5)]
            self.cl.append(list(L)); self.cl.append([-l for l in L]); self.rels.append(('R', L))
        for six in itertools.combinations(P, 6):
            for s in itertools.combinations(six, 2):
                if (six, s) in self.doneG or not (set(s) & self.U): continue
                self.doneG.add((six, s)); a, b, c, d = [k for k in six if k not in s]
                t = [self.chi(s + (a, b)), self.chi(s + (c, d)), self.chi(s + (a, c)), self.chi(s + (b, d)), self.chi(s + (a, d)), self.chi(s + (b, c))]
                self.rels.append(('G', t))
                for v in itertools.product((1, -1), repeat=6):
                    if abs(v[0]*v[1] - v[2]*v[3] + v[4]*v[5]) == 3: self.cl.append([-vi * ti for vi, ti in zip(v, t)])
    def transfer(self):
        V = self.V
        for j in range(V): self.relations(self.F8 | {j, (j + 1) % V})
    # ---- slots
    def fan_edges(self, u): return [(u + i) % self.V for i in range(2, self.V - 2)]
    def slot_lits(self, u, j):
        V = self.V; N = ORDER[:ORDER.index(u)]; a, c, j1 = (u - 1) % V, (u + 1) % V, (j + 1) % V
        Ts = ((a, u, j, j1), (c, u, j, j1), (a, u, c, j), (a, u, c, j1))
        out = []
        for T, want in zip(Ts, (1, -1, 1, -1)):       # +1 slot: g>0, h<0, r0>0, r1<0 in chi^N
            tw = -1 if len(set(T) & set(N)) % 2 else 1
            out.append(want * tw * self.chi(T))
        return out, set().union(*[set(T) for T in Ts])
    def slot(self, u, j):
        if (u, j) in self.slotvar: return self.slotvar[(u, j)]
        A, pts = self.slot_lits(u, j); p, m = self.new(), self.new()
        for a in A: self.cl.append([-p, a]); self.cl.append([-m, -a])
        self.cl.append([p] + [-a for a in A]); self.cl.append([m] + list(A))
        self.slotdef[(u, j)] = A; self.slotvar[(u, j)] = (p, m); return p, m
    def all_slots(self): return [(u, j) for u in ORDER for j in self.fan_edges(u)]
    def fix_slots(self):
        fe = {self.V - 1, 0, 1, 2, 3, 4, 5}; return [s for s in self.all_slots() if s[1] in fe]
    def arc_slots(self):
        fe = {self.V - 1, 0, 1, 2, 3, 4, 5}; return [s for s in self.all_slots() if s[1] not in fe]
    def cube(self, cube):
        L = NAME(self.V); return [s * self.chi(tuple(sorted(L[a] for a in four))) for four, s in cube]
    def bit(self, triple, p):
        L = NAME(self.V); return self.chi(tuple(sorted([L[a] for a in triple] + [p])))
    # ---- own exact counter:  out[k] <=> at least k of lits true  (k = 0..n)
    def counter(self, lits):
        prev = [None]                                   # prev[k] for k>=1 ; index 0 = constant true
        n = len(lits); cur = []
        for i, xl in enumerate(lits, 1):
            cur = [None] * (i + 1)
            for k in range(1, i + 1):
                v = self.new(); cur[k] = v
                a = prev[k] if k < len(prev) else None  # at least k among first i-1 (None = false when k > i-1)
                b = prev[k-1] if k - 1 >= 1 else 'T'    # at least k-1 among first i-1
                # v <=> a or (xl and b)
                if a is not None: self.cl.append([-a, v])
                if b == 'T':
                    self.cl.append([-xl, v]); self.cl.append([-v, xl] + ([a] if a is not None else []))
                else:
                    self.cl.append([-xl, -b, v]); self.cl.append([-v, xl] + ([a] if a is not None else [])); self.cl.append([-v, b] + ([a] if a is not None else []))
            prev = cur
        return cur                                      # cur[k], k = 1..n
    def weight_counter(self, slots):
        """returns function K -> assumption list for 'sum of slot values >= K' (None if impossible, [] if trivial)"""
        lits = []
        for s in slots: p, m = self.slot(*s); lits += [p, -m]
        out = self.counter(lits); ns = len(slots)
        def ge(K):
            k = K + ns
            if k <= 0: return []
            if k > len(lits): return None
            return [out[k]]
        return ge
    # ---- plain evaluation of a model
    def evaluate(self, model):
        val = {abs(l): (l > 0) for l in model}
        tv = lambda l: (1 if val[abs(l)] else -1) * (1 if l > 0 else -1)
        for kind, L in self.rels:
            if kind == 'R':
                s = [tv(l) for l in L]; assert not (all(v == 1 for v in s) or all(v == -1 for v in s)), 'R violated'
            else:
                t = [tv(l) for l in L]; assert abs(t[0]*t[1] - t[2]*t[3] + t[4]*t[5]) != 3, 'GP violated'
        sv = {}
        for key, A in self.slotdef.items():
            a = [tv(l) for l in A]; sv[key] = 1 if all(v == 1 for v in a) else (-1 if all(v == -1 for v in a) else 0)
        return sv

def solve_max(R, S, ge, assume, hi, lo):
    """largest K in [lo,hi] with assume + (weight >= K) satisfiable, or None"""
    for K in range(hi, lo - 1, -1):
        a = ge(K)
        if a is not None and S.solve(assumptions=list(assume) + a): return K
    return None
