"""sat421.py -- P421 PH4: all uniform rank-3 chirotopes on N labels with chi(012) = + and U >= K, by SAT enumeration.
Variables: one per triple (lex order, the order of the chirotope strings).  Axioms: every 3-term Grassmann-Pluecker relation
  { chi(a,b,c)chi(a,d,e), -chi(a,b,d)chi(a,c,e), chi(a,b,e)chi(a,c,d) } is not constant   (a; b<c<d<e, all distinct), chi alternating.
Crossing pair (i,j), j >= i+2: S = (i-1,i,j-1,j) = (a,b,c,d) is positive iff chi(bcd) = -chi(acd) = chi(abd) = -chi(abc).
Cardinality: at least K crossing pairs (pysat totalizer).  Models are enumerated with blocking clauses on the triple variables only."""
import itertools, sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def build(N, K=None, fix012=True, card=EncType.totalizer):
    T = list(itertools.combinations(range(N), 3)); var = {t: i + 1 for i, t in enumerate(T)}; nv = len(T); cl = []
    def lit(a, b, c):
        """(variable, sign) of chi at the ordered triple (a,b,c): sign of the sorting permutation."""
        L = [a, b, c]; s = 1
        for i in range(3):
            for j in range(2 - i):
                if L[j] > L[j + 1]: L[j], L[j + 1] = L[j + 1], L[j]; s = -s
        return var[tuple(L)], s
    for a in range(N):
        rest = [v for v in range(N) if v != a]
        for b, c, d, e in itertools.combinations(rest, 4):
            terms = [(lit(a, b, c), lit(a, d, e), 1), (lit(a, b, d), lit(a, c, e), -1), (lit(a, b, e), lit(a, c, d), 1)]
            vs = sorted(set(v for (p, q, s) in terms for v in (p[0], q[0])))
            for bits in itertools.product((1, -1), repeat=len(vs)):
                val = dict(zip(vs, bits))
                prods = [val[p[0]] * p[1] * val[q[0]] * q[1] * s for (p, q, s) in terms]
                if prods[0] == prods[1] == prods[2]: cl.append([-v if val[v] == 1 else v for v in vs])
    ys = []; pairs = []
    n = N - 1
    for i in range(1, n + 1):
        for j in range(i + 2, n + 1):
            a, b, c, d = i - 1, i, j - 1, j
            vs = [var[(b, c, d)], var[(a, c, d)], var[(a, b, d)], var[(a, b, c)]]; sg = [1, -1, 1, -1]
            nv += 1; y = nv; ys.append(y); pairs.append((i, j))
            for bits in itertools.product((1, -1), repeat=4):
                pos = len(set(b_ * s for b_, s in zip(bits, sg))) == 1
                base = [-v if b_ == 1 else v for v, b_ in zip(vs, bits)]
                cl.append(base + ([y] if pos else [-y]))
    if fix012: cl.append([var[(0, 1, 2)]])
    if K is not None and K > 0:
        enc = CardEnc.atleast(lits=ys, bound=K, top_id=nv, encoding=card); cl += enc.clauses; nv = max(nv, enc.nv)
    return T, var, cl, ys, pairs

def enumerate_tables(N, K, cap=None, solver='cadical153', report=20000, seconds=None, card=EncType.totalizer, fix012=True):
    """all crossing tables (sets of crossing pairs) with >= K pairs that some chirotope has: blocking clauses on the y variables only.
    returns (list of tables as tuples of 0/1 in the order of `pairs`, pairs, seconds, complete?)."""
    T, var, cl, ys, pairs = build(N, K, fix012, card); t0 = time.time(); out = []
    with Solver(name=solver, bootstrap_with=cl) as S:
        while S.solve():
            m = S.get_model(); tab = tuple(1 if m[y - 1] > 0 else 0 for y in ys); out.append(tab)
            S.add_clause([-y if b else y for y, b in zip(ys, tab)])
            if report and len(out) % report == 0: print('  ... %d tables, %.0f s' % (len(out), time.time() - t0), flush=True)
            if (cap and len(out) >= cap) or (seconds and time.time() - t0 > seconds): return out, pairs, time.time() - t0, False
    return out, pairs, time.time() - t0, True

class TableSolver:
    """all chirotopes (chi(012) = +) with exactly a given crossing table; one solver reused through a selector literal per table."""
    def __init__(self, N, solver='cadical153'):
        self.T, self.var, cl, self.ys, self.pairs = build(N, None, True); self.nT = len(self.T)
        self.S = Solver(name=solver, bootstrap_with=cl); self.top = max(max(abs(l) for l in c) for c in cl)
    def chirotopes(self, tab, cap=None):
        self.top += 1; sel = self.top; out = []
        assum = [sel] + [y if b else -y for y, b in zip(self.ys, tab)]
        while self.S.solve(assumptions=assum):
            m = self.S.get_model(); x = m[:self.nT]; out.append(''.join('+' if v > 0 else '-' for v in x))
            self.S.add_clause([-sel] + [-v for v in x])
            if cap and len(out) >= cap: break
        self.S.add_clause([-sel]); return out

def block_packing(tab, pairs):
    """maximum number of disjoint full 2x2 blocks (rows i, i+1; columns j, j+1; j >= i+3) in a crossing table: exact search."""
    Tset = {p for p, b in zip(pairs, tab) if b}
    blocks = [frozenset(((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))) for (i, j) in Tset
              if j >= i + 3 and (i + 1, j) in Tset and (i, j + 1) in Tset and (i + 1, j + 1) in Tset]
    blocks.sort(key=lambda b: sorted(b))
    best = [0]
    def rec(k, used, cnt):
        if cnt + (len(blocks) - k) <= best[0]: return
        if k == len(blocks):
            best[0] = max(best[0], cnt); return
        if not (blocks[k] & used): rec(k + 1, used | blocks[k], cnt + 1)
        rec(k + 1, used, cnt)
    rec(0, frozenset(), 0)
    return best[0]

def enumerate_models(N, K, out_path=None, cap=None, solver='cadical153', fix012=True, report=20000):
    T, var, cl, ys, pairs = build(N, K, fix012); nT = len(T); t0 = time.time(); cnt = 0
    out = open(out_path, 'w') if out_path else None; hist = {}
    with Solver(name=solver, bootstrap_with=cl) as S:
        while S.solve():
            m = S.get_model(); x = m[:nT]
            U = sum(1 for y in ys if m[y - 1] > 0); hist[U] = hist.get(U, 0) + 1; cnt += 1
            if out: out.write(''.join('+' if v > 0 else '-' for v in x) + ' %d\n' % U)
            S.add_clause([-v for v in x])
            if report and cnt % report == 0: print('  ... %d models, %.0f s' % (cnt, time.time() - t0), flush=True)
            if cap and cnt >= cap: break
        else:
            if out: out.close()
            return cnt, hist, time.time() - t0, True
    if out: out.close()
    return cnt, hist, time.time() - t0, False
