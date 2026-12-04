
# abschain.py -- Fable 5.2, 2026-12-03. Abstract max-plus chain bound for the pair's fans in the transfer relaxation.
# Names of the fixed points: ym=y-1=V-1, y=0, x=1, xp=x+1=2, tm=t-1, t, tp=t+1.  A "bit" is a triple of names; its value at a
# free point j is chi(sorted(triple + {j})) (plain sorted sign).  A "fixed bit" is a 4-set of names.
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tchain as tc
from pysat.solvers import Solver
NEG = -10**6
NAMES = ('ym', 'y', 'x', 'xp', 'tm', 't', 'tp')
def lab(V, t): return {'ym': V - 1, 'y': 0, 'x': 1, 'xp': 2, 'tm': t - 1, 't': t, 'tp': t + 1}

class Local:
    """F7 + the given free points; relations on F7 + each group; Lemma-T row signs at every free point; Lemma-T step conditions
    ONLY on t's three slots inside F7 and on the edges listed in tsteps (so a step model knows nothing about neighbouring edges)."""
    def __init__(self, V, t, groups, tsteps=(), lemmaT=True):
        self.V, self.t = V, t; E = self.E = tc.Enc(V, t); self.L = lab(V, t); F = set(E.F7)
        E.relations(F)
        pts = set()
        for G in groups: E.relations(F | set(G)); pts |= set(G)
        if not lemmaT: tsteps = ()                              # lemmaT=False: no assumption on t's fan at all
        else:
            for j in (V - 1, 0, 1): E.T_step(j)                 # t's three slots inside F7
            for p in sorted(pts): E.T_row(p)
        for e in tsteps:
            assert {e % V, (e + 1) % V} <= pts | F
            if e % V in tc.fan_steps(V, t): E.T_step(e)
        self.S = Solver(name='cadical195', bootstrap_with=E.cl); self.ncl = len(E.cl)
    def flush(self):
        E = self.E
        for c in E.cl[self.ncl:]: self.S.add_clause(c)
        self.ncl = len(E.cl)
    def bit(self, triple, j): return self.E.var([self.L[a] for a in triple] + [j])
    def fbit(self, four): return self.E.var([self.L[a] for a in four])
    def pair_slots(self, j, fans=(0, 1)):
        V = self.V; out = []
        for u in fans:
            if j % V in tc.fan_steps(V, u): out.append(self.E.slot(u, j))
        self.flush(); return out
    def maxweight(self, slots, assume):
        """max of the sum of the slot values under the assumptions; NEG if infeasible. slots: list of (p, m), at most 2 exact; more: greedy by totals"""
        S = self.S
        if not S.solve(assumptions=assume): return NEG
        n = len(slots)
        lower = lambda vec: [l for (p, m), a in zip(slots, vec) for l in ([p] if a == 1 else ([-m] if a == 0 else []))]
        for w in range(n, -n - 1, -1):
            for vec in itertools.product((1, 0, -1), repeat=n):
                if sum(vec) == w and S.solve(assumptions=assume + lower(vec)): return w
        raise RuntimeError

def qassume(M, bits, j, q): return [M.bit(b, j) * (1 if (q >> i) & 1 else -1) for i, b in enumerate(bits)]
def fassume(M, fbits, phi): return [M.fbit(b) * (1 if (phi >> i) & 1 else -1) for i, b in enumerate(fbits)]

def step_table(V, t, j, bits, fbits=(), phi=0):
    M = Local(V, t, [(j, j + 1)], [j]); sl = M.pair_slots(j); n = 1 << len(bits); fa = fassume(M, fbits, phi)
    T = [[NEG] * n for _ in range(n)]
    feasL = [M.S.solve(assumptions=fa + qassume(M, bits, j, q)) for q in range(n)]
    feasR = [M.S.solve(assumptions=fa + qassume(M, bits, j + 1, q)) for q in range(n)]
    for q in range(n):
        if not feasL[q]: continue
        for r in range(n):
            if feasR[r]: T[q][r] = M.maxweight(sl, fa + qassume(M, bits, j, q) + qassume(M, bits, j + 1, r))
    return T

def end_vector(V, t, p, edge_j, bits, fbits=(), phi=0):
    """free point p with a fixed neighbour; edge_j = the step index of that boundary edge"""
    M = Local(V, t, [(p,)], [edge_j]); sl = M.pair_slots(edge_j); fa = fassume(M, fbits, phi)
    return [M.maxweight(sl, fa + qassume(M, bits, p, q)) for q in range(1 << len(bits))]

def fixed_weight(V, t, fbits=(), phi=0):
    M = Local(V, t, []); sl = M.pair_slots(t - 1) + M.pair_slots(t)
    return M.maxweight(sl, fassume(M, fbits, phi))

# ---- max-plus ----
def mp_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[max(max((A[i][l] + B[l][j]) if A[i][l] > NEG // 2 and B[l][j] > NEG // 2 else NEG for l in range(k)), NEG) for j in range(m)] for i in range(n)]
def mp_vm(v, A): return mp_mul([v], A)[0]
def mp_dot(v, w): return max([a + b for a, b in zip(v, w) if a > NEG // 2 and b > NEG // 2] or [NEG])
