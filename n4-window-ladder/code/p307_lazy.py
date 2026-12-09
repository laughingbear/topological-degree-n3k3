# P307: LAZY COVER certificates for a window of K columns at rung 2j = R with SEVERAL free columns.
#   config: cols = [g or None]*K (None = free column), threshold T: claim  "sum of the gains of the free columns <= T - 1".
#   loop: (1) abstraction (sink states of the free cells only): find a joint pattern with total gain >= T not containing any certified
#         forbidden partial pattern;  (2) it is contradictory in the real system: shrink it to a minimal contradictory partial pattern
#         (drop rows while UNSAT);  (3) certify that partial pattern (lemmas by contradiction + pure propagation, own propagator);
#         (4) block it.  Ends when the abstraction is exhausted.  Output: p307_lazy_R{R}_{tag}_T{T}.jsonl (resumable).
import sys, itertools, json, time, os
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import p302_patterns as P, p303_farpair as F, p305_outer as O, p306_cert as C, p306_min as M, p307_gen as G
def labelled(R, cols, part):
    K = len(cols); c0, var, lit, f = G.setup(R, K); cls = []; seen = set(); FP = O.fulls(R)
    for k in range(K):
        for six in P.sixes_of(R, c0 + k, True):
            for sig in itertools.combinations(sorted(six), 2):
                rest = tuple(x for x in sorted(six) if x not in sig)
                if (sig, rest) in seen: continue
                seen.add((sig, rest))
                for cl in F.gp_cl(lit, sig, rest): cls.append((cl, ('GP', sig, rest)))
    def cell(r, ci): Gc, subs = F.cellsubs(r, c0 + ci); return lit(Gc), [lit(x) for x in subs]
    for ci, g in enumerate(cols):
        if g is None: continue
        for r, s in enumerate(FP[g], 1):
            gl, subs = cell(r, ci)
            if s == 1: cls += [([gl], ('sink', ci, r))] + [([-x], ('sink', ci, r)) for x in subs]
            else: cls += [([gl] + [-x for x in subs], ('nonneg', ci, r)), ([-gl] + subs, ('nonpos', ci, r))]
    for (ci, r), s in part.items():
        gl, subs = cell(r, ci)
        if s == '+': cls += [([gl], ('sink', ci, r))] + [([-x], ('sink', ci, r)) for x in subs]
        elif s == '-': cls += [([-gl], ('negsink', ci, r))] + [([x], ('negsink', ci, r)) for x in subs]
        else: cls += [([gl] + [-x for x in subs], ('nonneg', ci, r)), ([-gl] + subs, ('nonpos', ci, r))]
    return cls, var, lit, f, c0, cell
class Real:
    """the real system with selector-controlled states of the free cells"""
    def __init__(self, R, cols):
        cls, var, lit, f, c0, cell = labelled(R, cols, {}); cl = [c for c, lab in cls]; nv = len(var); self.sel = {}
        for ci, g in enumerate(cols):
            if g is not None: continue
            for r in range(1, R + 1):
                gl, subs = cell(r, ci); sp, sn, sz = nv + 1, nv + 2, nv + 3; nv += 3; self.sel[(ci, r)] = {'+': sp, '-': sn, '.': sz}
                cl.append([gl, -sp]); cl += [[-x, -sp] for x in subs]; cl.append([-gl, -sn]); cl += [[x, -sn] for x in subs]
                cl.append([gl] + [-x for x in subs] + [-sz]); cl.append([-gl] + subs + [-sz])
        self.so = Cadical153(bootstrap_with=cl)
    def unsat(self, part): return not self.so.solve(assumptions=[self.sel[k][s] for k, s in part.items()])
    def shrink(self, part):
        assert self.unsat(part), "REALISABLE pattern: the claimed bound is false"; cur = dict(part)
        core = set(self.so.get_core() or []); cur = {k: s for k, s in cur.items() if self.sel[k][s] in core}
        for k in sorted(cur, key=lambda k: (cur[k] != '.', k)):
            t = {a: b for a, b in cur.items() if a != k}
            if self.unsat(t): cur = t
        return cur
class Abst:
    def __init__(self, R, cols, T):
        self.cells = [(ci, r) for ci, g in enumerate(cols) if g is None for r in range(1, R + 1)]; self.p = {}; self.n = {}; nv = 0; cl = []
        for k in self.cells: self.p[k] = nv + 1; self.n[k] = nv + 2; nv += 2; cl.append([-self.p[k], -self.n[k]])
        lits = [self.p[k] for k in self.cells] + [-self.n[k] for k in self.cells]
        enc = CardEnc.atleast(lits, bound=T + len(self.cells), top_id=nv, encoding=EncType.seqcounter); self.so = Cadical153(bootstrap_with=cl + enc.clauses)
    def block(self, part):
        self.so.add_clause([(-self.p[k] if s == '+' else (-self.n[k] if s == '-' else None)) for k, s in part.items() if s != '.'] +
                           [x for k, s in part.items() if s == '.' for x in (self.p[k], self.n[k])])
    def next(self):
        if not self.so.solve(): return None
        m = set(l for l in self.so.get_model() if l > 0); return {k: ('+' if self.p[k] in m else ('-' if self.n[k] in m else '.')) for k in self.cells}
def certify(R, cols, part):
    cls, var, lit, f, c0, cell = labelled(R, cols, part); pb = G.Prob(cls, var, f, c0); best = None
    if not pb.up([])[0]: best = []
    else:
        for cand in (pb.planar, list(var.values())):
            seq = M.collect(pb, cand)
            if seq is None: continue
            m = M.minimise(pb, seq)
            if best is None or len(m) < len(best): best = m
            if len(best) <= 2: break
    pb.so.delete(); key = [[ci, r, s] for (ci, r), s in sorted(part.items())]
    if best is None: return {"R": R, "cols": cols, "partial": key, "failed": True}
    inv = pb.inv; steps = []; tosign = lambda l: (list(inv[abs(l)]), 1 if l > 0 else -1)
    for t in range(len(best) + 1):
        units = best[:t] + ([-best[t]] if t < len(best) else []); core = C.step_core(cls, units, rounds=1); assert core is not None
        steps.append({"relations": sum(1 for l in core if l[0] == 'GP'), "uses": [[l[0], list(l[1]), list(l[2])] if l[0] == 'GP' else list(l) for l in core]})
    return {"R": R, "cols": cols, "partial": key, "lemmas": [tosign(l) for l in best], "steps": steps}
def run(R, cols, T, tmax=150):
    tag = ','.join('x' if g is None else str(g) for g in cols).replace(',', '_'); out = f"p307_lazy_R{R}_{tag}_T{T}.jsonl"; t0 = time.time()
    ab = Abst(R, cols, T); n = 0; nf = 0
    if os.path.exists(out):
        for l in open(out):
            c = json.loads(l)
            if c.get("done"): print(f"R={R} cols {cols} T={T}: already complete ({n} certificates)"); return True
            ab.block({(ci, r): s for ci, r, s in c["partial"]}); n += 1
    real = Real(R, cols)
    while True:
        p = ab.next()
        if p is None: open(out, "a").write(json.dumps({"done": True, "count": n}) + "\n"); print(f"R={R} cols {cols} T={T}: COMPLETE, {n} certificates, {nf} failed [{time.time()-t0:.0f}s]", flush=True); return True
        if time.time() - t0 > tmax: print(f"R={R} cols {cols} T={T}: {n} certificates so far, time budget reached [{time.time()-t0:.0f}s]", flush=True); return False
        part = real.shrink(p); c = certify(R, cols, part); nf += bool(c.get("failed")); open(out, "a").write(json.dumps(c) + "\n"); ab.block(part); n += 1
if __name__ == "__main__":
    R = int(sys.argv[1]); cols = [None if x == 'x' else int(x) for x in sys.argv[2].split(',')]; T = int(sys.argv[3]); run(R, cols, T, float(sys.argv[4]) if len(sys.argv) > 4 else 150)
