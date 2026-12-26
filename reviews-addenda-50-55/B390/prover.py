# Human-checkable chain from a core: unit propagation over (directions, time comparisons) + smallest case split.  B390, own.
# Facts: ("d", Q, sg)  direction of quadruple Q is sg;  ("<", x, y)  time x before time y  (x, y: quadruple tuples or "t1".."t6").
import sys, json, itertools
from lib import *
J = json.load(open(sys.argv[1])); n = J["n"]; mem = [tuple(m) for m in J["members"]]
ORD = J.get("order", list(range(len(mem))))
MAXD = int(sys.argv[2]) if len(sys.argv) > 2 else 3
fives = []; mconds = []
for c in J["core"]:
    if c.startswith("R5"): fives.append(tuple(int(x) for x in c[3:].split("_")))
    elif c.startswith("M"):
        k, v = c[1:].split("_v"); k = int(k); v = int(v); T = mem[k]; Q = tuple(sorted(T + (v,)))
        mconds.append((k, v, Q, 1 if Q.index(v) % 2 == 0 else -1))
qs5 = {S: [tuple(y for y in S if y != S[x]) for x in range(5)] for S in fives}
quads = sorted(set(q for S in fives for q in qs5[S]) | set(m[2] for m in mconds))
tn = lambda k: "t%d" % (k+1)
def nm(x): return x if isinstance(x, str) else "T(" + ",".join(map(str, x)) + ")"
def fs(f): return ("dir %s = %s" % (nm(f[1]), "+" if f[2] > 0 else "-")) if f[0] == "d" else "%s < %s" % (nm(f[1]), nm(f[2]))

class Contra(Exception): pass
MEMO = {}
def propagate(facts, explain=True):
    """facts: dict fact -> (reason, parents). returns (ok, facts, contradiction parents)"""
    def add(f, reason, parents):
        if f in facts: return False
        facts[f] = (reason, tuple(parents))
        if f[0] == "d" and ("d", f[1], -f[2]) in facts: raise Contra(("both directions for " + nm(f[1]), (f, ("d", f[1], -f[2]))))
        if f[0] == "<" and ("<", f[2], f[1]) in facts: raise Contra(("%s both before and after %s" % (nm(f[1]), nm(f[2])), (f, ("<", f[2], f[1]))))
        return True
    try:
        changed = True
        while changed:
            changed = False
            # transitivity
            ls = [f for f in facts if f[0] == "<"]
            succ = {}
            for f in ls: succ.setdefault(f[1], []).append(f[2])
            for f in ls:
                for z in succ.get(f[2], []):
                    if z == f[1]: raise Contra(("cycle", (f, ("<", f[2], z))))
                    changed |= add(("<", f[1], z), "chain", [f, ("<", f[2], z)])
            # members
            for k, v, Q, r in mconds:
                t = tn(k); lab = "member %d %s against corner %d needs state %s of %s" % (k+1, mem[k], v, "+" if r > 0 else "-", nm(Q))
                for sg in (1, -1):
                    if ("d", Q, sg) in facts:
                        changed |= add(("<", Q, t) if sg == r else ("<", t, Q), lab, [("d", Q, sg)])
                if ("<", Q, t) in facts: changed |= add(("d", Q, r), lab, [("<", Q, t)])
                if ("<", t, Q) in facts: changed |= add(("d", Q, -r), lab, [("<", t, Q)])
            # five-sets
            for S in fives:
                q = qs5[S]
                known = [f for f in facts if (f[0] == "d" and f[1] in q) or (f[0] == "<" and f[1] in q and f[2] in q)]
                def alive(kn):
                    out = []
                    for dirs, order in TYPES:
                        pos = {q[x]: i for i, x in enumerate(order)}
                        if all((dirs[q.index(f[1])] == f[2]) if f[0] == "d" else (pos[f[1]] < pos[f[2]]) for f in kn): out.append((dirs, order, pos))
                    return out
                key = (S, frozenset(known))
                if not explain and key in MEMO:
                    m = MEMO[key]
                    if m is None: raise Contra(("no type of five-set %s fits" % (S,), tuple(known)))
                    for c in m:
                        if c not in facts: changed |= add(c, "five-set %s" % (S,), known)
                    continue
                al = alive(known)
                def forced(al):
                    out = []
                    for x in range(5):
                        for sg in (1, -1):
                            if all(a[0][x] == sg for a in al): out.append(("d", q[x], sg))
                    for x, y in itertools.permutations(range(5), 2):
                        if all(a[2][q[x]] < a[2][q[y]] for a in al): out.append(("<", q[x], q[y]))
                    return out
                def minimal(kn, test):
                    kn = list(kn)
                    if not explain: return kn
                    for f in list(kn):
                        tr = [g for g in kn if g != f]
                        if test(alive(tr)): kn = tr
                    return kn
                if not explain: MEMO[key] = forced(al) if al else None
                if not al:
                    raise Contra(("no type of five-set %s fits" % (S,), tuple(minimal(known, lambda a: not a))))
                for c in forced(al):
                    if c not in facts:
                        par = minimal(known, lambda a, c=c: c in forced(a))
                        changed |= add(c, "five-set %s" % (S,), par)
        return True, None
    except Contra as e:
        return False, e.args[0]

def search(facts, depth):
    """returns proof tree or None: ('leaf', facts, contra) or ('split', Q, tree+, tree-, facts)"""
    facts = dict(facts)
    ok, con = propagate(facts)
    if not ok: return ("leaf", facts, con), 1
    if depth == 0: return None, 0
    best = None
    for Q in quads:
        if ("d", Q, 1) in facts or ("d", Q, -1) in facts: continue
        subs = []; tot = 0
        for sg in (1, -1):
            f2 = dict(facts); f2[("d", Q, sg)] = ("CASE", ())
            tr, sz = search(f2, depth-1)
            if tr is None: subs = None; break
            subs.append(tr); tot += sz
        if subs and (best is None or tot < best[1]): best = (("split", Q, subs[0], subs[1], facts), tot)
        if best and best[1] == 2: break
    return best if best else (None, 0)

def show(tree, base, ind=""):
    if tree[0] == "leaf":
        facts, (msg, par) = tree[1], tree[2]
        need = []; seen = set()
        def visit(f):
            if f in seen: return
            seen.add(f)
            for p in facts[f][1]: visit(p)
            need.append(f)
        for p in par: visit(p)
        for f in need:
            if f in base: continue
            r, ps = facts[f]
            print(ind + "  %-38s  [%s%s]" % (fs(f), r, ("; from " + ", ".join(fs(p) for p in ps)) if ps else ""))
        print(ind + "  CONTRADICTION: %s  [from %s]" % (msg, "; ".join(fs(p) for p in par)))
        return len([f for f in need if f not in base])
    _, Q, a, b, facts = tree
    tot = 0
    for sg, sub in ((1, a), (-1, b)):
        print(ind + "CASE dir %s = %s:" % (nm(Q), "+" if sg > 0 else "-"))
        tot += show(sub, base, ind + "  ")
    return tot


MQ = sorted(set(m[2] for m in mconds))
def cands(facts):
    out = []
    for Q in MQ:
        if ("d", Q, 1) not in facts and ("d", Q, -1) not in facts: out.append((("d", Q, 1), ("d", Q, -1)))
    if out: return out
    for Q in quads:
        if ("d", Q, 1) not in facts and ("d", Q, -1) not in facts: out.append((("d", Q, 1), ("d", Q, -1)))
    seen = set()
    for S in fives:
        for a, b in [(qs5[S][x], qs5[S][(x+1) % 5]) for x in range(5)]:
            if (a, b) in seen: continue
            seen.add((a, b))
            if ("<", a, b) not in facts and ("<", b, a) not in facts: out.append((("<", a, b), ("<", b, a)))
    return out
import time
T0 = time.time()
def greedy(facts, depth=0):
    init = dict(facts); facts = dict(facts)
    ok, con = propagate(facts, False)
    if not ok:
        ok, con = propagate(init, True); assert not ok
        return ("leaf", init, con), 1
    if time.time() - T0 > TL: raise TimeoutError
    best = None
    for fa, fb in cands(facts):
        res = []
        for f in (fa, fb):
            f2 = dict(facts); f2[f] = ("CASE", ())
            ok2, con2 = propagate(f2, False)
            res.append((ok2, len(f2) - len(facts)))
        closed = (not res[0][0]) + (not res[1][0])
        gain = min(r[1] for r in res if r[0]) if closed < 2 else 10**6
        score = (closed, gain)
        if best is None or score > best[0]: best = (score, fa, fb)
        if closed == 2: break
    _, fa, fb = best
    subs = []; tot = 0
    for f in (fa, fb):
        f2 = dict(facts); f2[f] = ("CASE", ())
        tr, sz = greedy(f2, depth+1); subs.append(tr); tot += sz
    return ("split", (fa, fb), subs[0], subs[1], facts), tot
def show2(tree, ind=""):
    if tree[0] == "leaf":
        facts, (msg, par) = tree[1], tree[2]
        need = []; seen = set()
        def visit(f):
            if f in seen: return
            seen.add(f)
            for p in facts[f][1]: visit(p)
            need.append(f)
        for p in par: visit(p)
        c = 0
        for f in need:
            r, ps = facts[f]
            if r in ("ORDER", "CASE"): continue
            c += 1
            print(ind + "%-40s [%s%s]" % (fs(f), r, ("; from " + ", ".join(fs(p) for p in ps)) if ps else ""))
        print(ind + "CONTRADICTION: %s  [from %s]" % (msg, "; ".join(fs(p) for p in par)))
        return c
    _, (fa, fb), a, b, facts = tree
    tot = 0
    for f, sub in ((fa, a), (fb, b)):
        print(ind + "CASE %s:" % fs(f))
        tot += show2(sub, ind + "    ")
    return tot
TL = float(sys.argv[2]) if len(sys.argv) > 2 else 120
base = {}
for i in range(len(ORD)-1): base[("<", tn(ORD[i]), tn(ORD[i+1]))] = ("ORDER", ())
print("core: %d five-sets %s, %d member conditions; quadruples involved: %d" % (len(fives), fives, len(mconds), len(quads)))
print("notation: T(i,j,k,l) = change time of quadruple i<j<k<l; dir + : before T diagonal ik is lower, after T diagonal jl is lower; dir - the reverse.")
f0 = dict(base); ok, con = propagate(f0)
print("facts forced without any case split: %d" % (len(f0) - len(base)))
for f in f0:
    if f0[f][0] not in ("ORDER",): print("   %-40s [%s%s]" % (fs(f), f0[f][0], ("; from " + ", ".join(fs(p) for p in f0[f][1])) if f0[f][1] else ""))
sys.stdout.flush()
try:
    tree, sz = greedy(base)
    print("case tree with %d leaves" % sz)
    steps = show2(tree)
    print("derivation steps printed: %d" % steps)
except TimeoutError:
    print("time limit: no complete tree")
