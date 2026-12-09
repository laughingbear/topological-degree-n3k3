# P303 (2026-12-08, Fable 5.2): far-pair reading for "j j x => x <= 1" (real 3-column system, F_R + two P293 sets).
#   core_raw(R, first, second, rows3, shapes=True, rounds=6) -> (items, propagation_refuted); items = raw selectors
#       ('GP', col, sigma, rest) / ('nonneg', col, row) / ('nonpos', col, row); rows3 = rows of column 3 forced to be + sinks
#   trace(R, first, second, rows3, items) -> list of steps (unit propagation restricted to the cone of the conflict)
# Run: python3 p303_farpair.py R i1 i2 [noshapes]
import sys, os, itertools, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Cadical153
import p302_patterns as P
psign = P.psign
def setup(R):
    c0 = R + 2; pts = list(range(R+2)) + [c0, c0+1, c0+2, c0+3]
    var = {T: n+1 for n, T in enumerate(itertools.combinations(pts, 4))}
    lit = lambda t: var[tuple(sorted(t))] * psign(t)
    f = lambda x: ','.join(('c%d' % (y - c0)) if y >= c0 else str(y) for y in x)
    return c0, var, lit, f
def gp_cl(lit, sig, rest):
    a, b, c, d = rest
    Lg = [lit(sig+(a,b)), lit(sig+(c,d)), lit(sig+(a,c)), lit(sig+(b,d)), lit(sig+(a,d)), lit(sig+(b,c))]
    out = []
    for bits in itertools.product((0,1), repeat=6):
        t1 = 1 if bits[0]==bits[1] else -1; t2 = -(1 if bits[2]==bits[3] else -1); t3 = 1 if bits[4]==bits[5] else -1
        if t1 == t2 == t3: out.append([(-l if bt else l) for l, bt in zip(Lg, bits)])
    return out
def cellsubs(i, c): Gc = (i, i+1, c, c+1); return Gc, [Gc[:b] + (0,) + Gc[b+1:] for b in range(4)]
def assumptions(R, first, second, rows3, lit, c0):
    ass = []
    def sinkl(i, c): G, subs = cellsubs(i, c); return [lit(G)] + [-lit(s) for s in subs]
    for ci, pat in enumerate((first, second)):
        for i, s in enumerate(pat, 1):
            if s == 1: ass += sinkl(i, c0 + ci)
    for i in rows3: ass += sinkl(i, c0 + 2)
    return ass
def item_clauses(R, first, second, lit, c0, it):
    if it[0] == 'GP': return gp_cl(lit, it[2], it[3])
    if it[0] == 'unit': return [[lit(it[1]) * it[2]]]          # a case assumption chi(T) = sign
    G, subs = cellsubs(it[2], c0 + it[1])
    if it[0] == 'nonneg': return [[lit(G)] + [-lit(x) for x in subs]]
    return [[-lit(G)] + [lit(x) for x in subs]]
def all_items(R, first, second, shapes=True):
    c0 = R + 2; items = []; seen = set()
    for c in (c0, c0+1, c0+2):
        for six in P.sixes_of(R, c, shapes):
            for sig in itertools.combinations(sorted(six), 2):
                rest = tuple(x for x in sorted(six) if x not in sig)
                if (sig, rest) in seen: continue
                seen.add((sig, rest)); items.append(('GP', c - c0, sig, rest))
    for ci in range(3):
        for i in range(1, R+1):
            items.append(('nonneg', ci, i))
            if ci < 2 and (first, second)[ci][i-1] == 0: items.append(('nonpos', ci, i))
    return items
def core_raw(R, first, second, rows3, shapes=True, rounds=6, restrict=None):
    c0, var, lit, f = setup(R); items = all_items(R, first, second, shapes)
    if restrict: items = [it for it in items if restrict(it)]
    nv = len(var); hard = []; sel = {}
    for it in items:
        nv += 1; sel[nv] = it
        for cl in item_clauses(R, first, second, lit, c0, it): hard.append(cl + [-nv])
    ass = assumptions(R, first, second, rows3, lit, c0)
    so = Cadical153(bootstrap_with=hard)
    if so.solve(assumptions=ass + list(sel)): so.delete(); return None, False
    core = [x for x in so.get_core() if x in sel]; best = None
    for r in range(rounds):
        cur = list(core); random.Random(r).shuffle(cur); n = 0
        while n < len(cur):
            t = cur[:n] + cur[n+1:]
            if not so.solve(assumptions=ass + t): cur = t
            else: n += 1
        if best is None or len(cur) < len(best): best = cur
    ok, _ = so.propagate(assumptions=ass + best); so.delete()
    return [sel[x] for x in sorted(best)], (not ok)
def describe(it, f, c0):
    if it[0] == 'GP': return f"GP s={{{f(it[2])}}} on {{{f(it[3])}}}"
    if it[0] == 'unit': return f"CASE chi({f(it[1])}) = {it[2]:+d}"
    return f"({it[2]},c{it[1]}) not a {'negative' if it[0]=='nonneg' else 'positive'} sink"
def trace(R, first, second, rows3, items):
    c0, var, lit, f = setup(R); inv = {v: k for k, v in var.items()}
    cls = []
    for it in items:
        for cl in item_clauses(R, first, second, lit, c0, it): cls.append((cl, describe(it, f, c0)))
    val = {}; reason = {}; order = []
    for l in assumptions(R, first, second, rows3, lit, c0): val[abs(l)] = 1 if l > 0 else -1; reason[abs(l)] = None
    conflict = None
    while conflict is None:
        new = []
        for cl, why in cls:
            st = [val.get(abs(l), 0) * (1 if l > 0 else -1) for l in cl]
            if 1 in st: continue
            unk = [l for l, s in zip(cl, st) if s == 0]
            if not unk: conflict = (cl, why); break
            if len(unk) == 1 and abs(unk[0]) not in dict(new): new.append((abs(unk[0]), (unk[0], cl, why)))
        if conflict: break
        if not new: return None
        for v, (l, cl, why) in new:
            val[v] = 1 if l > 0 else -1; reason[v] = (cl, why); order.append(v)
    need = set(abs(l) for l in conflict[0]); stack = list(need)
    while stack:
        v = stack.pop()
        if reason.get(v):
            for l in reason[v][0]:
                if abs(l) != v and abs(l) not in need: need.add(abs(l)); stack.append(abs(l))
    steps = [f"chi({f(inv[v])}) = {val[v]:+d}   [{reason[v][1]}]" for v in order if v in need]
    steps.append(f"CONTRADICTION   [{conflict[1]}]")
    used = sorted(set(s[s.index('['):] for s in steps))
    return steps, used
if __name__ == "__main__":
    R = int(sys.argv[1]); rows3 = [int(x) for x in sys.argv[2:] if x.isdigit()]; shapes = 'noshapes' not in sys.argv
    A, B = P.checker(R); items, prop = core_raw(R, A, B, rows3, shapes)
    if items is None: print("SAT"); sys.exit()
    c0, var, lit, f = setup(R); gp = [it for it in items if it[0] == 'GP']
    print(f"R={R} rows {rows3} shapes={shapes}: {len(gp)} relations + {len(items)-len(gp)} facts; propagation-refuted {prop}")
    for it in items: print("   ", describe(it, f, c0))
    if prop:
        steps, used = trace(R, A, B, rows3, items); print(f" trimmed trace: {len(steps)-1} derived signs, {len(used)} distinct reasons")
        for s in steps: print("   ", s)
