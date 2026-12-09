# P306: certificate generator for ALL two-full-column statements at one rung (default 2j = 6):
#   configurations cols = [g0, g1, g2], one entry None = the free column, the others full with gap index g (0 = A, j = B);
#   (g, None, g') for all g, g';  (0, j, None), (j, 0, None), (None, 0, j), (None, j, 0)   [consecutive full columns are checkerboards].
# For every pair i < i2 (distance >= 2) of rows of the free column that do not sink in an adjacent full column:
#   form A (rows i+1, i2-1 of the free column not - sinks) if that is contradictory, else form W (rows i-1, i2+1 not - sinks).
# Certificate format and method as p306_cert.py (lemmas by contradiction + pure propagation, deletion-minimal uses).
import sys, itertools, json, time, random
from pysat.solvers import Cadical153
import p302_patterns as P, p303_farpair as F, p305_outer as O, p306_cert as C, p306_min as M
def labelled(R, cols, i, i2, notneg):
    c0, var, lit, f = F.setup(R); cls = []; seen = set(); FP = O.fulls(R); fc = cols.index(None)
    for c in (c0, c0+1, c0+2):
        for six in P.sixes_of(R, c, True):
            for sig in itertools.combinations(sorted(six), 2):
                rest = tuple(x for x in sorted(six) if x not in sig)
                if (sig, rest) in seen: continue
                seen.add((sig, rest))
                for cl in F.gp_cl(lit, sig, rest): cls.append((cl, ('GP', sig, rest)))
    def cell(r, ci): G, subs = F.cellsubs(r, c0 + ci); return lit(G), [lit(x) for x in subs]
    for ci, g in enumerate(cols):
        if g is None: continue
        for r, s in enumerate(FP[g], 1):
            gl, subs = cell(r, ci)
            if s == 1: cls += [([gl], ('sink', ci, r))] + [([-x], ('sink', ci, r)) for x in subs]
            else: cls += [([gl] + [-x for x in subs], ('nonneg', ci, r)), ([-gl] + subs, ('nonpos', ci, r))]
    for r in (i, i2): gl, subs = cell(r, fc); cls += [([gl], ('sink', fc, r))] + [([-x], ('sink', fc, r)) for x in subs]
    for r in notneg:
        if 1 <= r <= R: gl, subs = cell(r, fc); cls.append(([gl] + [-x for x in subs], ('nonneg', fc, r)))
    return cls, var, lit, f, c0
class Prob:
    def __init__(self, R, cls, var, f, c0):
        self.so = Cadical153(bootstrap_with=[c for c, lab in cls]); self.ass = []; self.var = var; self.f = f; self.inv = {v: T for T, v in var.items()}
        self.planar = [v for T, v in var.items() if T[0] == 0 and T[3] >= c0 and T[2] < c0]
    def up(self, extra): return self.so.propagate(assumptions=extra)
    def name(self, l): return f"chi({self.f(self.inv[abs(l)])})={'+' if l > 0 else '-'}"
def certify(R, cols, i, i2):
    for form in ("A", "W"):
        notneg = [i+1, i2-1] if form == "A" else [i-1, i2+1]; cls, var, lit, f, c0 = labelled(R, cols, i, i2, notneg)
        chk = Cadical153(bootstrap_with=[c for c, lab in cls]); unsat = not chk.solve(); chk.delete()
        if unsat: break
    else: return None
    pb = Prob(R, cls, var, f, c0); best = None
    if not pb.up([])[0]: best = []
    else:
        for cand in (pb.planar, list(var.values()), list(reversed(list(var.values())))):
            seq = M.collect(pb, cand)
            if seq is None: continue
            m = M.minimise(pb, seq)
            if best is None or len(m) < len(best): best = m
    pb.so.delete()
    if best is None: return {"cols": cols, "pair": [i, i2], "form": form, "failed": True}
    inv = pb.inv; steps = []; tosign = lambda l: (list(inv[abs(l)]), 1 if l > 0 else -1)
    for t in range(len(best) + 1):
        units = best[:t] + ([-best[t]] if t < len(best) else []); core = C.step_core(cls, units); assert core is not None
        labs, chain = C.up([c for c in cls if c[1] in set(core)], units, inv, f)
        steps.append({"claim": (tosign(best[t]) if t < len(best) else "contradiction"), "relations": sum(1 for l in core if l[0] == 'GP'),
                      "uses": [[l[0], list(l[1]), list(l[2])] if l[0] == 'GP' else list(l) for l in core], "chain": chain})
    return {"R": R, "cols": cols, "pair": [i, i2], "form": form, "lemmas": [tosign(l) for l in best], "steps": steps}
def configs(R):
    j = R // 2; out = [[g, None, g2] for g in range(j + 1) for g2 in range(j + 1)]
    return out + [[0, j, None], [j, 0, None], [None, 0, j], [None, j, 0]]
def free_rows(R, cols):
    FP = O.fulls(R); fc = cols.index(None); adj = [k for k in (fc - 1, fc + 1) if 0 <= k <= 2]
    return [r for r in range(1, R + 1) if all(FP[cols[k]][r-1] == 0 for k in adj)]
if __name__ == "__main__":
    R = int(sys.argv[1]); out = []; t = time.time(); nfail = 0
    for cols in configs(R):
        fr = free_rows(R, cols)
        for i, i2 in itertools.combinations(fr, 2):
            if i2 - i < 2: continue
            c = certify(R, cols, i, i2)
            if c is None: print(f"  cols {cols} pair ({i},{i2}): NEITHER form contradictory", flush=True); nfail += 1; continue
            if c.get("failed"): print(f"  cols {cols} pair ({i},{i2}) form {c['form']}: no failed-literal certificate", flush=True); nfail += 1; continue
            out.append(c); print(f"  cols {cols} pair ({i},{i2}) form {c['form']}: {len(c['lemmas'])} lemmas; relations per step {[s['relations'] for s in c['steps']]}", flush=True)
    json.dump(out, open(f"p306_certs_all_R{R}.json", "w"), indent=0); print(f"R={R}: {len(out)} certificates, {nfail} pairs without one [{time.time()-t:.0f}s]")
