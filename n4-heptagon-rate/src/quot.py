# P496: quotient chains of the span-1 heptagon chain, edge weights computed exactly by SAT (pysat, cadical153).
# A feature set is (FH, FS): FH = list of 4-subsets of 0..6 (heptagon signs kept in the class, constant along walks),
# FS = list of 3-subsets T of 0..6 (state sign chi(T + (c,)) of the column point c kept in the class).
# Class of (H, s) = (H|FH, s|FS).  Edge weight (same H|FH) = max gain over ALL 9-point GP sign maps with the given projections.
# Sound: every real walk of the full chain maps to a quotient walk of at least the same weight.
import sys, itertools, time
from fractions import Fraction
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from col9 import *

class Col:
    def __init__(self, extra_clauses=()):
        cl, self.nrel = gp_clauses()
        self.top = NX
        self.P = {}; self.N = {}
        for r in range(1, 6):
            g, subs = sink_lits(r)
            self.top += 1; P = self.top; self.top += 1; N = self.top
            self.P[r] = P; self.N[r] = N
            cl.append([-P, g]); cl += [[-P, -s] for s in subs]
            cl.append([g] + [-s for s in subs] + [N])
        lits = [self.P[r] for r in range(1, 6)] + [-self.N[r] for r in range(1, 6)]
        self.sel = {}
        for t in range(-4, 6):       # selector sel[t] -> gain >= t   (gain = #P - #N = #P + #notN - 5)
            b = t + 5
            self.top += 1; sel = self.top; self.sel[t] = sel
            if b <= 0: continue
            if b > 10: cl.append([-sel]); continue
            enc = CardEnc.atleast(lits=lits, bound=b, top_id=self.top, encoding=EncType.seqcounter)
            self.top = max(self.top, enc.nv)
            for c in enc.clauses: cl.append([-sel] + c)
        self.clauses = cl + [list(c) for c in extra_clauses]
        import os as _os; self.s = Solver(name=_os.environ.get('P496_SOLVER', 'cadical153'), bootstrap_with=self.clauses)
        self.ncalls = 0
    def maxgain(self, assum):
        """max gain under assumptions (list of literals on X vars); None if infeasible"""
        self.ncalls += 1
        if not self.s.solve(assumptions=assum): return None, None
        m = self.s.get_model(); sg = {v: (1 if m[v - 1] > 0 else -1) for v in range(1, NX + 1)}
        g = gain_of(sg); best = sg
        while True:
            self.ncalls += 1
            if not self.s.solve(assumptions=assum + [self.sel[g + 1]]): return g, best
            m = self.s.get_model(); sg = {v: (1 if m[v - 1] > 0 else -1) for v in range(1, NX + 1)}
            g2 = gain_of(sg); assert g2 >= g + 1; g = g2; best = sg

def feat_lits(FH, FS):
    hl = [VAR[tuple(S)] for S in FH]
    jl = [VAR[tuple(T) + (7,)] for T in FS]
    kl = [VAR[tuple(T) + (8,)] for T in FS]
    return hl, jl, kl

def build_quotient(FH, FS, col=None, verbose=True):
    col = col or Col()
    hl, jl, kl = feat_lits(FH, FS)
    nh, ns = len(hl), len(jl)
    W = {}   # (hbits, c, c') -> weight
    t0 = time.time()
    for hb in range(1 << nh):
        ah = [hl[i] if hb >> i & 1 else -hl[i] for i in range(nh)]
        if not col.s.solve(assumptions=ah): continue
        # feasible state classes for this hb
        feas = []
        for c in range(1 << ns):
            aj = [jl[i] if c >> i & 1 else -jl[i] for i in range(ns)]
            if col.s.solve(assumptions=ah + aj): feas.append(c)
        for c in feas:
            aj = [jl[i] if c >> i & 1 else -jl[i] for i in range(ns)]
            for c2 in feas:
                ak = [kl[i] if c2 >> i & 1 else -kl[i] for i in range(ns)]
                g, _ = col.maxgain(ah + aj + ak)
                if g is not None: W[hb, c, c2] = g
    if verbose: print(f"  quotient: FH {nh} bits, FS {ns} bits, edges {len(W)}, SAT calls {col.ncalls}, {time.time()-t0:.1f}s", flush=True)
    return W

def max_cycle_mean(nodes, edges):
    """exact max cycle mean (Karp) of a digraph; edges = list (u, v, w) with integer w. Returns Fraction or None."""
    idx = {u: i for i, u in enumerate(nodes)}; n = len(nodes)
    if n == 0: return None
    NEG = -10**9
    inc = [[] for _ in range(n)]
    for u, v, w in edges: inc[idx[v]].append((idx[u], w))
    # Karp with a virtual source: D[0][v] = 0 for all v (valid for max cycle mean over all cycles)
    D = [[0] * n]
    for k in range(1, n + 1):
        prev = D[-1]; cur = [NEG] * n
        for v in range(n):
            b = NEG
            for u, w in inc[v]:
                if prev[u] > NEG and prev[u] + w > b: b = prev[u] + w
            cur[v] = b
        D.append(cur)
    best = None
    for v in range(n):
        if D[n][v] <= NEG: continue
        m = min(Fraction(D[n][v] - D[k][v], n - k) for k in range(n) if D[k][v] > NEG)
        if best is None or m > best: best = m
    return best

def rate_of(W):
    """max over H-classes of the max cycle mean; also window maxima W_k (free start) for k = 1..16"""
    byh = {}
    for (hb, c, c2), w in W.items(): byh.setdefault(hb, []).append((c, c2, w))
    best = None; Lk = [None] * 17
    for hb, ed in byh.items():
        nodes = sorted({u for u, v, w in ed} | {v for u, v, w in ed})
        m = max_cycle_mean(nodes, ed)
        if m is not None and (best is None or m > best): best = m
        x = {u: 0 for u in nodes}
        for k in range(1, 17):
            y = {}
            for u, v, w in ed:
                if u in x and (v not in y or x[u] + w > y[v]): y[v] = x[u] + w
            x = y
            if not x: break
            mk = max(x.values())
            if Lk[k] is None or mk > Lk[k]: Lk[k] = mk
    return best, Lk[1:]

if __name__ == '__main__':
    # control: pure fan-sign quotient, FS = {(0, r, r+1)}, no H bits
    FS = [(0, r, r + 1) for r in range(1, 6)]
    W = build_quotient([], FS)
    m, Lk = rate_of(W)
    print("fan-sign quotient: classes", len({c for h, c, d in W}), "rate", m, "=", float(m), "L1..16", Lk)
