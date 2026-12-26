# Lemma chain for the core, then backward minimisation: every step = "these <=2 five-sets + these member conditions +
# these time inequalities + these earlier facts force this fact" (each step verified by z3 here; small enough to redo by hand
# with the 20-type table).  B390, own.
import sys, json, time, itertools
import z3
from lib import *
from solve import build
J = json.load(open(sys.argv[1])); n = J["n"]; mem = [tuple(m) for m in J["members"]]
names = J["core"]; t0 = time.time()
s, (tau, dr, t, labels) = build(n, mem, use_r5=True, track=True, r5_form="table")
fives = [c for c in names if c.startswith("R5")]; mnames = [c for c in names if c.startswith("M")]
ordn = ["t%d<t%d" % (i+1, i+2) for i in range(len(mem)-1)]; orde = {("t%d<t%d" % (i+1, i+2)): t[i] < t[i+1] for i in range(len(mem)-1)}
def mtext(c):
    k, v = c[1:].split("_v"); k = int(k); v = int(v); T = mem[k]; Q = tuple(sorted(T + (v,))); r = "+" if Q.index(v) % 2 == 0 else "-"
    return "m%d%s vs corner %d: state %s of %s at t%d" % (k+1, str(T).replace(" ", ""), v, r, "T(" + ",".join(map(str, Q)) + ")", k+1)
quads = sorted(set(tuple(y for y in S if y != x) for c in fives for S in [tuple(int(v) for v in c[3:].split("_"))] for x in S))
nmq = lambda Q: "T(" + ",".join(map(str, Q)) + ")"
atoms = [("dir %s = +" % nmq(Q), "dir %s = -" % nmq(Q), dr[Q]) for Q in quads]
atoms += [("%s < t%d" % (nmq(Q), k+1), "t%d < %s" % (k+1, nmq(Q)), tau[Q] < t[k]) for Q in quads for k in range(len(mem))]
atoms += [("%s < %s" % (nmq(A), nmq(B)), "%s < %s" % (nmq(B), nmq(A)), tau[A] < tau[B]) for A, B in itertools.combinations(quads, 2)]
base = [labels[c] for c in mnames] + list(orde.values())
facts = []   # (text, expr, sub)
closed = None
for rnd in range(6):
    new = 0
    for size in (1, 2):
        for sub in itertools.combinations(fives, size):
            so = z3.Solver(); so.add(base); so.add([f[1] for f in facts]); so.add([labels[c] for c in sub])
            if so.check() == z3.unsat: closed = sub; break
            m = so.model(); cand = [(a, z3.is_true(m.eval(a[2], model_completion=True))) for a in atoms]
            for _ in range(4):
                so.push(); so.add(z3.Or([a[2] != v for a, v in cand]))
                r = so.check()
                if r == z3.sat:
                    m2 = so.model(); cand = [(a, v) for a, v in cand if z3.is_true(m2.eval(a[2], model_completion=True)) == v]
                so.pop()
                if r != z3.sat: cand = [] if r == z3.unsat else cand; break
            # (if the Or of all negations is unsat, every remaining candidate is implied)
            if r == z3.unsat:
                m3 = None
                so2 = z3.Solver(); so2.add(base); so2.add([f[1] for f in facts]); so2.add([labels[c] for c in sub]); so2.check(); m = so2.model()
                cand = [(a, z3.is_true(m.eval(a[2], model_completion=True))) for a in atoms]
                cand = [(a, v) for a, v in cand]
            for a, v in cand:
                f = a[2] if v else z3.Not(a[2])
                so.push(); so.add(z3.Not(f)); r = so.check(); so.pop()
                if r == z3.unsat:
                    chk = z3.Solver(); chk.add(list(orde.values())); chk.add([g[1] for g in facts]); chk.add(z3.Not(f))
                    if chk.check() == z3.unsat: continue
                    facts.append((a[0] if v else a[1], f, sub)); new += 1
        if closed: break
    if closed or new == 0: break
print("forward pass: %d facts, closed by five-sets %s [%.0fs]" % (len(facts), closed, time.time()-t0), flush=True)
assert closed
def entails(sub, prem, goal):
    so = z3.Solver(); so.add([labels[c] for c in sub]); so.add(prem)
    if goal is not None: so.add(z3.Not(goal))
    return so.check() == z3.unsat
def minimise(sub, idx, goal):
    """premises: earlier facts (indices < idx), member conditions, order pairs. Delete greedily."""
    pool = [("F", i) for i in range(idx-1, -1, -1)] + [("M", c) for c in mnames] + [("O", o) for o in ordn]
    ex = lambda p: facts[p[1]][1] if p[0] == "F" else (labels[p[1]] if p[0] == "M" else orde[p[1]])
    keep = list(pool)
    assert entails(sub, [ex(p) for p in keep], goal)
    for p in pool:
        tr = [q for q in keep if q != p]
        if entails(sub, [ex(q) for q in tr], goal): keep = tr
    sub2 = list(sub)
    for c in sub:
        tr = [x for x in sub2 if x != c]
        if entails(tr, [ex(q) for q in keep], goal): sub2 = tr
    return sub2, keep
need = {}; todo = [len(facts)]
while todo:
    i = todo.pop()
    if i in need: continue
    sub, keep = minimise(closed if i == len(facts) else facts[i][2], i, None if i == len(facts) else facts[i][1])
    need[i] = (sub, keep)
    todo += [p[1] for p in keep if p[0] == "F"]
order_ = sorted(need); num = {i: k+1 for k, i in enumerate(order_)}
print("CHAIN: %d facts + final contradiction.  T(i,j,k,l) = change time of that quadruple; dir + : diagonal ik lower before T, jl lower after T." % (len(order_)-1))
out = []
for i in order_:
    sub, keep = need[i]
    head = "CONTRADICTION" if i == len(facts) else "(%d) %s" % (num[i], facts[i][0])
    line = "%s\n      five-sets: %s | members: %s | times: %s | earlier: %s" % (head, "; ".join("{" + c[3:].replace("_", ",") + "}" for c in sub),
            "; ".join(mtext(p[1]) for p in keep if p[0] == "M") or "-", ", ".join(p[1] for p in keep if p[0] == "O") or "-",
            ", ".join("(%d)" % num[p[1]] for p in sorted(keep) if p[0] == "F") or "-")
    print(line); out.append(line)
used5 = sorted(set(c for i in need for c in need[i][0])); usedm = sorted(set(p[1] for i in need for p in need[i][1] if p[0] == "M"))
print("chain uses %d five-sets, %d member conditions [%.0fs]" % (len(used5), len(usedm), time.time()-t0))
