# P306: lookahead proof search for a gap statement of the middle column (full, x, full), real 3-column system, F_R + two P293 sets.
#   closure: unit propagation + failed literals to a fixpoint;  then case splits (planar signs preferred), recursively.
import sys, itertools, time
from pysat.solvers import Cadical153
import p302_patterns as P, p303_farpair as F, p305_outer as O, p305_survey as S
class Prob:
    def __init__(self, R, g, g2, i, i2, notneg, keep=None):
        FP = O.fulls(R); self.R = R; cl, ass0, lit, c0, nv = S.build(R, FP[g], FP[g2], keep); self.lit = lit; self.c0 = c0
        sk = lambda r: (lambda gl, subs: [gl] + [-x for x in subs])(*S.cell(lit, c0, r))
        for r in notneg:
            if 1 <= r <= R: gl, subs = S.cell(lit, c0, r); cl.append([gl] + [-x for x in subs])
        self.so = Cadical153(bootstrap_with=cl); self.ass = ass0 + sk(i) + sk(i2)
        c0_, var, lit_, f = F.setup(R); self.var = var; self.f = f; self.inv = {v: T for T, v in var.items()}
        c1, c2 = c0 + 1, c0 + 2
        self.planar = [v for T, v in var.items() if T[0] == 0 and T[3] in (c1, c2) and T[2] < c0]
    def up(self, extra):
        ok, props = self.so.propagate(assumptions=self.ass + extra); return ok, props
    def name(self, l): return f"chi({self.f(self.inv[abs(l)])})={'+' if l > 0 else '-'}"
def closure(pb, extra, cand, log, maxround=6):
    """failed-literal closure; returns (conflict?, extra')"""
    extra = list(extra)
    for rd in range(maxround):
        ok, props = pb.up(extra)
        if not ok: return True, extra
        known = set(abs(l) for l in props) | set(abs(l) for l in extra) | set(abs(l) for l in pb.ass); new = []
        for v in cand:
            if v in known: continue
            for s in (1, -1):
                if not pb.up(extra + [s * v])[0]: new.append(-s * v); break
        if not new: return False, extra
        log.append(("FL", [pb.name(l) for l in new])); extra += new
    ok, _ = pb.up(extra); return (not ok), extra
def prove(pb, extra, depth, cand, trace, indent=""):
    log = []; conf, extra = closure(pb, extra, cand, log)
    nfl = sum(len(x[1]) for x in log)
    if conf: trace.append(f"{indent}closed by propagation after {nfl} failed literals"); return True
    if depth == 0: trace.append(f"{indent}OPEN after {nfl} failed literals"); return False
    ok, props = pb.up(extra); known = set(abs(l) for l in props) | set(abs(l) for l in extra)
    # one split that closes both sides after closure? try planar signs first, then all
    for pool, tag in ((pb.planar, "planar"), (list(pb.var.values()), "any")):
        for v in pool:
            if v in known: continue
            t1, t2 = [], []
            if prove(pb, extra + [v], depth - 1, cand, t1, indent + "    ") and prove(pb, extra + [-v], depth - 1, cand, t2, indent + "    "):
                trace.append(f"{indent}{nfl} failed literals, then split ({tag}) on {pb.name(v)}:"); trace.extend(t1); trace.append(f"{indent}  and {pb.name(-v)}:"); trace.extend(t2); return True
        if depth > 1: break
    trace.append(f"{indent}no split of depth {depth} found after {nfl} failed literals"); return False
if __name__ == "__main__":
    R = int(sys.argv[1]); g, g2, i, i2 = map(int, sys.argv[2:6]); mode = sys.argv[6]; depth = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    notneg = [i+1, i2-1] if mode == "A" else [i-1, i2+1]
    pb = Prob(R, g, g2, i, i2, notneg); t = time.time(); tr = []
    cand = pb.planar if 'planarFL' in sys.argv else list(pb.var.values())
    ok = prove(pb, [], depth, cand, tr); print(f"R={R} (g,g')=({g},{g2}) pair ({i},{i2}) form {mode}: {'PROVED' if ok else 'not proved'} at split depth <= {depth} [{time.time()-t:.0f}s]")
    for s in tr: print("  ", s[:230])
