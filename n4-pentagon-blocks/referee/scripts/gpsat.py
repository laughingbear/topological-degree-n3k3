#!/usr/bin/env python3
"""Referee's own SAT encoder for signed-sink maxima in the GP relaxation (all 3-term Grassmann-Pluecker relations, uniform rank 4).
Variables: one per 4-subset of the point set, true = chi(sorted tuple) = +1.
GP: for every 6-subset and every 2-subset lambda of it, with the other four a<b<c<d:
    the three products  chi(l a b)chi(l c d),  -chi(l a c)chi(l b d),  chi(l a d)chi(l b c)  are NOT all equal.
Sinks (two-sided, exact): cell (A_i, A_{i+1}, J, K) seen from A_0 is a +sink iff chi(i,i+1,J,K)=+ and every in-place
replacement of one entry by A_0 gives -, and a -sink iff the opposite.  Gain = #(+sinks) - #(-sinks).
"""
import itertools
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

def perm_parity(t):
    inv = sum(1 for a in range(len(t)) for b in range(a + 1, len(t)) if t[a] > t[b]); return inv % 2

class GP:
    def __init__(self, npts):
        self.npts = npts; self.pts = list(range(npts))
        self.var = {S: i + 1 for i, S in enumerate(itertools.combinations(self.pts, 4))}
        self.nv = len(self.var); self.cl = []; self._eq = {}
    def new(self): self.nv += 1; return self.nv
    def lit(self, t):
        v = self.var[tuple(sorted(t))]; return -v if perm_parity(t) else v
    def eq(self, a, b):
        key = (min(a, b), max(a, b))
        if key not in self._eq:
            e = self.new(); self._eq[key] = e
            self.cl += [[-e, -a, b], [-e, a, -b], [e, a, b], [e, -a, -b]]
        return self._eq[key]
    def add_gp(self):
        for six in itertools.combinations(self.pts, 6):
            for lam in itertools.combinations(six, 2):
                a, b, c, d = [x for x in six if x not in lam]
                e1 = self.eq(self.lit(lam + (a, b)), self.lit(lam + (c, d)))   # +1 iff product term1 = +
                e2 = self.eq(self.lit(lam + (a, c)), self.lit(lam + (b, d)))   # term2 = -(product) = + iff NOT e2
                e3 = self.eq(self.lit(lam + (a, d)), self.lit(lam + (b, c)))
                self.cl.append([-e1, e2, -e3])      # forbid term1=+, term2=+, term3=+  i.e. e1, not e2, e3
                self.cl.append([e1, -e2, e3])       # forbid all -
    def sink_vars(self, origin, cell):
        """returns (P, N) variables: P <-> cell is +sink seen from origin, N <-> -sink"""
        g = self.lit(cell); subs = [self.lit(cell[:a] + (origin,) + cell[a + 1:]) for a in range(4)]
        P = self.new(); N = self.new()
        self.cl.append([-P, g]); self.cl += [[-P, -s] for s in subs]; self.cl.append([P, -g] + subs)
        self.cl.append([-N, -g]); self.cl += [[-N, s] for s in subs]; self.cl.append([N, g] + [-s for s in subs])
        return P, N
    def gain_atleast(self, pn, T):
        """sum(P) - sum(N) >= T   <=>   sum(P) + sum(not N) >= T + #N"""
        lits = [p for p, n in pn] + [-n for p, n in pn]
        enc = CardEnc.atleast(lits, bound=T + len(pn), top_id=self.nv, encoding=EncType.totalizer)
        self.nv = max(self.nv, enc.nv); return enc.clauses
    def solve(self, extra):
        s = Cadical153(bootstrap_with=self.cl + extra); r = s.solve(); m = s.get_model() if r else None; s.delete(); return r, m

def polygon_window(n, m, T, closed=False):
    """base n-gon 0..n-1 (rows 1..n-2 seen from 0), m columns: open window = m+1 further points, closed = m points cyclically"""
    npts = n + m + (0 if closed else 1); g = GP(npts); g.add_gp()
    cols = [(n + q, n + (q + 1) % m) for q in range(m)] if closed else [(n + q, n + q + 1) for q in range(m)]
    pn = [g.sink_vars(0, (i, i + 1, J, K)) for (J, K) in cols for i in range(1, n - 1)]
    return g, g.gain_atleast(pn, T), pn

def cyclic_staircase(V, T, rows=None):
    """C(V,4): points 0..V-1; staircase cells (i,i+1,j,j+1), 1<=i, i+2<=j<=V-2, seen from 0; optionally restrict rows"""
    g = GP(V); g.add_gp(); pn = []
    for i in range(1, V - 3):
        if rows is not None and i not in rows: continue
        for j in range(i + 2, V - 1):
            pn.append(g.sink_vars(0, (i, i + 1, j, j + 1)))
    return g, g.gain_atleast(pn, T), pn

def verify_model(g, model, origin, cells):
    """independent recheck of a SAT model: decode chi, recheck every 3-term GP relation on every 6-subset, recount gain"""
    chi = {S: (1 if model[v - 1] > 0 else -1) for S, v in g.var.items()}
    def ch(t): return chi[tuple(sorted(t))] * (-1 if perm_parity(t) else 1)
    bad = 0
    for six in itertools.combinations(g.pts, 6):
        for lam in itertools.combinations(six, 2):
            a, b, c, d = [x for x in six if x not in lam]
            t = (ch(lam + (a, b)) * ch(lam + (c, d)), -ch(lam + (a, c)) * ch(lam + (b, d)), ch(lam + (a, d)) * ch(lam + (b, c)))
            if t[0] == t[1] == t[2]: bad += 1
    gain = 0
    for cell in cells:
        s = ch(cell); reps = [ch(cell[:a] + (origin,) + cell[a + 1:]) for a in range(4)]
        if all(r == -s for r in reps): gain += s
    return bad, gain, chi

if __name__ == '__main__':
    import sys, time
    kind = sys.argv[1]
    if kind in ('win', 'cyc'):
        n, m, T = map(int, sys.argv[2:5]); t0 = time.time()
        g, card, pn = polygon_window(n, m, T, closed=(kind == 'cyc')); tb = time.time() - t0
        r, model = g.solve(card)
        print(f'n={n} m={m} {kind} gain>={T}: {"SAT" if r else "UNSAT"} [build {tb:.0f}s solve {time.time()-t0-tb:.0f}s vars {g.nv} clauses {len(g.cl)+len(card)}]', flush=True)
        if r:
            cols = [(n + q, n + (q + 1) % m) for q in range(m)] if kind == 'cyc' else [(n + q, n + q + 1) for q in range(m)]
            cells = [(i, i + 1, J, K) for (J, K) in cols for i in range(1, n - 1)]
            bad, gain, chi = verify_model(g, model, 0, cells)
            print(f'   model verified independently: GP violations {bad}, recounted gain {gain}', flush=True)
            if '--dump' in sys.argv: print('   chi:', ''.join('+' if chi[S] > 0 else '-' for S in sorted(chi)))
    elif kind == 'stair':
        V, T = int(sys.argv[2]), int(sys.argv[3]); rows = None
        args = [a for a in sys.argv[4:] if not a.startswith("--")]
        if len(args) >= 2: rows = set(range(int(args[0]), int(args[1]) + 1))
        t0 = time.time(); g, card, pn = cyclic_staircase(V, T, rows); tb = time.time() - t0
        r, model = g.solve(card)
        if r:
            cells = [(i, i + 1, j, j + 1) for i in range(1, V - 3) if rows is None or i in rows for j in range(i + 2, V - 1)]
            bad, gain, chi = verify_model(g, model, 0, cells); print(f'   model verified independently: GP violations {bad}, recounted gain {gain}')
        print(f'C({V},4) staircase{"" if rows is None else " rows "+str(sorted(rows))} sum>={T}: {"SAT" if r else "UNSAT"} [build {tb:.0f}s solve {time.time()-t0-tb:.0f}s vars {g.nv} clauses {len(g.cl)+len(card)}]', flush=True)
