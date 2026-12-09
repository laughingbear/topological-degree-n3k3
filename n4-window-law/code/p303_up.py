# P303: PURE unit propagation tools (no SAT solver state: Cadical's propagate() after solve() calls also uses learnt clauses, so
# "propagation-refuted" must be judged on a fresh clause set).  All in the real 3-column system after two given full columns.
#   up(R, first, second, plus3, items, nonneg3=None) -> None (no conflict) or (steps, used_item_indices)   [cone of the conflict only]
#   up_core(R, first, second, plus3, items) -> deletion-minimal item list on which pure unit propagation still refutes
import sys, os, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p302_patterns as P, p303_farpair as F
def up(R, first, second, plus3, items, want_steps=True):
    c0, var, lit, f = F.setup(R); inv = {v: k for k, v in var.items()}
    cls = []; occ = {}
    for n, it in enumerate(items):
        for cl in F.item_clauses(R, first, second, lit, c0, it):
            k = len(cls); cls.append((cl, n))
            for l in cl: occ.setdefault(abs(l), []).append(k)
    val = {}; reason = {}; order = []; queue = []
    for l in F.assumptions(R, first, second, plus3, lit, c0):
        val[abs(l)] = 1 if l > 0 else -1; reason[abs(l)] = None; queue.append(abs(l))
    conflict = None; qi = 0
    def check(k):
        cl, n = cls[k]; unk = None; cnt = 0
        for l in cl:
            s = val.get(abs(l), 0) * (1 if l > 0 else -1)
            if s == 1: return None
            if s == 0: cnt += 1; unk = l
        if cnt == 0: return 'conflict'
        if cnt == 1: return unk
        return None
    # level-by-level (breadth first) so that the derivation is short
    frontier = list(queue); first_pass = True
    while frontier and conflict is None:
        cand = set(range(len(cls))) if first_pass else set()      # first pass: every clause (unit clauses of CASE items included)
        first_pass = False
        for v in frontier: cand.update(occ.get(v, []))
        new = []
        for k in sorted(cand):
            r = check(k)
            if r == 'conflict': conflict = k; break
            if r is not None and abs(r) not in val and abs(r) not in dict(new): new.append((abs(r), (r, k)))
        if conflict is not None: break
        frontier = []
        for v, (l, k) in new:
            val[v] = 1 if l > 0 else -1; reason[v] = k; order.append(v); frontier.append(v)
    if conflict is None: return None
    need = set(abs(l) for l in cls[conflict][0]); stack = list(need); used = {cls[conflict][1]}
    while stack:
        v = stack.pop()
        if reason.get(v) is not None:
            used.add(cls[reason[v]][1])
            for l in cls[reason[v]][0]:
                if abs(l) not in need: need.add(abs(l)); stack.append(abs(l))
    steps = [f"chi({f(inv[v])}) = {val[v]:+d}   [{F.describe(items[cls[reason[v]][1]], f, c0)}]" for v in order if v in need]
    steps.append(f"CONTRADICTION   [{F.describe(items[cls[conflict][1]], f, c0)}]")
    return steps, sorted(used)
def up_core(R, first, second, plus3, items, rounds=4):
    r = up(R, first, second, plus3, items)
    if r is None: return None
    cur = [items[n] for n in r[1]]; best = None
    for rd in range(rounds):
        c = list(cur); random.Random(rd).shuffle(c); n = 0
        while n < len(c):
            t = c[:n] + c[n+1:]
            if up(R, first, second, plus3, t) is not None: c = t
            else: n += 1
        if best is None or len(c) < len(best): best = c
    return best
def gap_items(R, first, second, i, i2, lo=None, hi=None, shapes=True, extra=None):
    c0 = R + 2; lo = 1 if lo is None else lo; hi = R + 1 if hi is None else hi
    def keep(it):
        if it[0] == 'GP':
            if not all(v == 0 or v >= c0 or lo <= v <= hi for v in it[2] + it[3]): return False
            return extra(it, c0) if extra else True
        if it[0] == 'nonneg' and it[1] == 2: return it[2] in (i+1, i2-1)
        return lo <= it[2] <= hi - 1
    return [it for it in F.all_items(R, first, second, shapes) if keep(it)]
def gap(R, i, i2, lo=None, hi=None, show=False, shapes=True, extra=None, tag=""):
    A, B = P.checker(R); items = gap_items(R, A, B, i, i2, lo, hi, shapes, extra)
    core = up_core(R, A, B, [i, i2], items); c0, var, lit, f = F.setup(R)
    if core is None: print(f"R={R} gap ({i},{i2}) verts [{lo},{hi}] {tag}: pure UP does NOT refute"); return None
    gp = [it for it in core if it[0] == 'GP']; vs = sorted(set(v for it in gp for v in it[2] + it[3] if v < c0))
    print(f"R={R} gap ({i},{i2}) verts [{lo},{hi}] {tag}: pure-UP core {len(gp)} rel + {len(core)-len(gp)} facts; vertices {vs}", flush=True)
    if show:
        steps, used = up(R, A, B, [i, i2], core)
        for it in core: print("    ", F.describe(it, f, c0))
        print(f"  chain: {len(steps)-1} signs")
        for s in steps: print("    ", s)
    return core
if __name__ == "__main__":
    for a in sys.argv[1:]:
        p = a.split(':'); R, i, i2 = int(p[0]), int(p[1]), int(p[2]); span = 'span' in p
        gap(R, i, i2, lo=(i if span else None), hi=(i2 + 1 if span else None), show=('s' in p), shapes=('n' not in p))
