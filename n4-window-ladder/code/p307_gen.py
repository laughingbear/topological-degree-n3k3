# P307: certificates for a window of K columns with ONE free column and all other columns full (gap indices), rung 2j = R.
#   statement = a PARTIAL sink pattern of the free column (row -> '+', '-', '.') that is contradictory.
#   table(R, cols)            realisable full patterns of the free column (SAT)
#   cover(R, cols, bound)     greedy cover of all patterns with gain > bound by minimal forbidden partial patterns
#   certify(R, cols, part)    failed-literal certificate (lemmas by contradiction + pure propagation), steps re-derived by an own propagator
# cols = list of K entries: gap index g (0 = A .. j = B) or None for the free column.   Column vertices c_0..c_K = R+2..R+2+K.
import sys, itertools, json, time, random, os
from pysat.solvers import Cadical153
import p302_patterns as P, p303_farpair as F, p305_outer as O, p306_cert as C, p306_min as M
def setup(R, K):
    c0 = R + 2; pts = list(range(R + 2)) + [c0 + k for k in range(K + 1)]
    var = {T: n + 1 for n, T in enumerate(itertools.combinations(pts, 4))}; lit = lambda t: var[tuple(sorted(t))] * F.psign(t)
    f = lambda x: ','.join(('c%d' % (y - c0)) if y >= c0 else str(y) for y in x); return c0, var, lit, f
def labelled(R, cols, part=None):
    K = len(cols); c0, var, lit, f = setup(R, K); cls = []; seen = set(); FP = O.fulls(R); fc = cols.index(None)
    for k in range(K):
        for six in P.sixes_of(R, c0 + k, True):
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
    for r, s in (part or {}).items():
        gl, subs = cell(r, fc)
        if s == '+': cls += [([gl], ('sink', fc, r))] + [([-x], ('sink', fc, r)) for x in subs]
        elif s == '-': cls += [([-gl], ('negsink', fc, r))] + [([x], ('negsink', fc, r)) for x in subs]
        else: cls += [([gl] + [-x for x in subs], ('nonneg', fc, r)), ([-gl] + subs, ('nonpos', fc, r))]
    return cls, var, lit, f, c0, cell
def table(R, cols):
    cls, var, lit, f, c0, cell = labelled(R, cols); fc = cols.index(None); cl = [c for c, lab in cls]; nv = len(var); sel = {}
    for r in range(1, R + 1):
        gl, subs = cell(r, fc); nv += 1; a = nv; nv += 1; b = nv; sel[r] = (gl, subs, a, b)
        cl.append([gl] + [-x for x in subs] + [-a]); cl.append([-gl] + subs + [-b])
    so = Cadical153(bootstrap_with=cl); sat = []
    def ass(p):
        out = []
        for r, s in enumerate(p, 1):
            gl, subs, a, b = sel[r]
            out += ([gl] + [-x for x in subs]) if s == 1 else (([-gl] + subs) if s == -1 else [a, b])
        return out
    for p in itertools.product((-1, 0, 1), repeat=R):
        if so.solve(assumptions=ass(p)): sat.append(''.join('+' if s == 1 else ('-' if s == -1 else '.') for s in p))
    so.delete(); return sat
def minforb(R, sat):
    forb = {q: not any(all(c == '*' or c == s for c, s in zip(q, p)) for p in sat) for q in itertools.product('*-.+', repeat=R)}
    return [''.join(q) for q, fb in forb.items() if fb and not any(q[k] != '*' and forb[q[:k] + ('*',) + q[k+1:]] for k in range(R))]
def cover(R, sat, bound):
    mins = minforb(R, sat); gain = lambda p: p.count('+') - p.count('-')
    todo = set(''.join(p) for p in itertools.product('-.+', repeat=R) if gain(''.join(p)) > bound); assert not (todo & set(sat)), "a realisable pattern exceeds the bound"
    ext = lambda q, p: all(c == '*' or c == s for c, s in zip(q, p)); chosen = []
    mins.sort(key=lambda q: sum(c != '*' for c in q))
    while todo:
        best = max(mins, key=lambda q: (sum(1 for p in todo if ext(q, p)), -sum(c != '*' for c in q)))
        hit = {p for p in todo if ext(best, p)}; assert hit; chosen.append(best); todo -= hit
    return chosen, len(mins)
class Prob:
    def __init__(self, cls, var, f, c0):
        self.so = Cadical153(bootstrap_with=[c for c, lab in cls]); self.var = var; self.f = f; self.inv = {v: T for T, v in var.items()}; self.ass = []
        self.planar = [v for T, v in var.items() if T[0] == 0 and T[3] >= c0 and T[2] < c0]
    def up(self, extra): return self.so.propagate(assumptions=extra)
    def name(self, l): return f"chi({self.f(self.inv[abs(l)])})={'+' if l > 0 else '-'}"
def certify(R, cols, q):
    part = {r: s for r, s in enumerate(q, 1) if s != '*'}; cls, var, lit, f, c0, cell = labelled(R, cols, part)
    pb = Prob(cls, var, f, c0); best = None
    if not pb.up([])[0]: best = []
    else:
        for cand in (pb.planar, list(var.values())):
            seq = M.collect(pb, cand)
            if seq is None: continue
            m = M.minimise(pb, seq)
            if best is None or len(m) < len(best): best = m
            if len(best) <= 2: break
    pb.so.delete()
    if best is None: return {"R": R, "cols": cols, "pattern": q, "failed": True}
    inv = pb.inv; steps = []; tosign = lambda l: (list(inv[abs(l)]), 1 if l > 0 else -1)
    for t in range(len(best) + 1):
        units = best[:t] + ([-best[t]] if t < len(best) else []); core = C.step_core(cls, units, rounds=1); assert core is not None
        steps.append({"claim": (tosign(best[t]) if t < len(best) else "contradiction"), "relations": sum(1 for l in core if l[0] == 'GP'),
                      "uses": [[l[0], list(l[1]), list(l[2])] if l[0] == 'GP' else list(l) for l in core]})
    return {"R": R, "cols": cols, "pattern": q, "lemmas": [tosign(l) for l in best], "steps": steps}
if __name__ == "__main__":
    R = int(sys.argv[1]); cols = [None if x == 'x' else int(x) for x in sys.argv[2].split(',')]; bound = int(sys.argv[3]); tmax = float(sys.argv[4]) if len(sys.argv) > 4 else 150
    tag = sys.argv[2].replace(',', '_'); tfile = f"p307_table_R{R}_{tag}.json"; cfile = f"p307_certs_R{R}_{tag}.jsonl"; t0 = time.time()
    if os.path.exists(tfile): d = json.load(open(tfile))
    else:
        sat = table(R, cols); ch, nmin = cover(R, sat, bound); d = {"R": R, "cols": cols, "bound": bound, "sat": sat, "cover": ch, "nmin": nmin}; json.dump(d, open(tfile, "w"))
    gain = lambda p: p.count('+') - p.count('-')
    print(f"R={R} cols {cols}: realisable {len(d['sat'])}, max gain {max(map(gain, d['sat']))}; minimal forbidden {d['nmin']}; cover of gain > {bound}: {len(d['cover'])} patterns, fixed rows <= {max(sum(c != '*' for c in q) for q in d['cover'])} [{time.time()-t0:.0f}s]", flush=True)
    done = set(json.loads(l)["pattern"] for l in open(cfile)) if os.path.exists(cfile) else set()
    for q in d["cover"]:
        if q in done: continue
        if time.time() - t0 > tmax: print("   time budget reached; rerun to continue"); break
        c = certify(R, cols, q); open(cfile, "a").write(json.dumps(c) + "\n")
        print(f"   {q}: " + ("NO certificate" if c.get("failed") else f"{len(c['lemmas'])} lemmas, relations {[s['relations'] for s in c['steps']]}") + f" [{time.time()-t0:.0f}s]", flush=True)
    n = sum(1 for l in open(cfile)) if os.path.exists(cfile) else 0; print(f"   certificates on file: {n} of {len(d['cover'])}")
