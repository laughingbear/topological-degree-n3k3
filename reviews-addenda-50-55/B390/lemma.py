# (b) which pairwise inequalities between the six times does the core need?  (a) lemma chain: facts implied by <= 2 five-sets.
import sys, json, time, itertools
import z3
from lib import *
from solve import build, SIX11
J = json.load(open(sys.argv[1])); n = J["n"]; mem = [tuple(m) for m in J["members"]]
names = J["core"]; t0 = time.time()
s, (tau, dr, t, labels) = build(n, mem, use_r5=True, track=True, r5_form="table")
cons = [labels[c] for c in names if c != "ORDER"]
def unsat(extra):
    so = z3.Solver(); so.add(cons); so.add(extra); return so.check() == z3.unsat
pairs = [(i, j) for i in range(6) for j in range(i+1, 6)]
assert unsat([t[i] < t[j] for i, j in pairs])
keep = list(pairs)
for pr in sorted(pairs, key=lambda p: p[0]-p[1]):       # try to drop long-range pairs last? (short gaps first)
    tr = [p for p in keep if p != pr]
    if unsat([t[i] < t[j] for i, j in tr]): keep = tr
print("(b) core constraints + ONLY these time inequalities are already unsatisfiable:", ["t%d<t%d" % (i+1, j+1) for i, j in keep], "[%.1fs]" % (time.time()-t0), flush=True)
json.dump(keep, open("needed_time_pairs.json", "w"))
# second attempt with other deletion order
keep2 = list(pairs)
for pr in sorted(pairs, key=lambda p: p[1]-p[0]):
    tr = [p for p in keep2 if p != pr]
    if unsat([t[i] < t[j] for i, j in tr]): keep2 = tr
print("(b') other deletion order:", ["t%d<t%d" % (i+1, j+1) for i, j in keep2], "[%.1fs]" % (time.time()-t0), flush=True)
# (a) lemma chain
fives = [c for c in names if c.startswith("R5")]; ms = [labels[c] for c in names if c.startswith("M")]
quads = sorted(set(tuple(y for y in S if y != x) for c in fives for S in [tuple(int(v) for v in c[3:].split("_"))] for x in S))
nmq = lambda Q: "T(" + ",".join(map(str, Q)) + ")"
atoms = [("dir %s = +" % nmq(Q), dr[Q]) for Q in quads] + [("%s < t%d" % (nmq(Q), k+1), tau[Q] < t[k]) for Q in quads for k in range(6)]
atoms += [("%s < %s" % (nmq(A), nmq(B)), tau[A] < tau[B]) for A, B in itertools.combinations(quads, 2)]
known = [t[i] < t[i+1] for i in range(5)]; chain = []
for rnd in range(6):
    new = 0
    for size in (1, 2):
        for sub in itertools.combinations(fives, size):
            if time.time()-t0 > float(sys.argv[2]): break
            so = z3.Solver(); so.add(ms); so.add(known); so.add([labels[c] for c in sub])
            if so.check() == z3.unsat:
                print("CONTRADICTION reached from five-sets", sub, "and the facts so far"); chain.append(("CONTRADICTION", sub)); new = -1; break
            m = so.model(); cand = [(nm_, a, z3.is_true(m.eval(a, model_completion=True))) for nm_, a in atoms]
            for _ in range(3):   # prune with a few more models
                so.push(); so.add(z3.Or([a != v for _, a, v in cand][:400])) if cand else None
                if so.check() == z3.sat:
                    m2 = so.model(); cand = [(x, a, v) for x, a, v in cand if z3.is_true(m2.eval(a, model_completion=True)) == v]
                    so.pop()
                else: so.pop(); break
            for nm_, a, v in cand:
                so.push(); so.add(a != v); r = so.check(); so.pop()
                if r == z3.unsat:
                    f = a if v else z3.Not(a)
                    chk = z3.Solver(); chk.add(known); chk.add(z3.Not(f))
                    if chk.check() == z3.unsat: continue   # already known
                    known.append(f); new += 1; chain.append((("" if v else "NOT ") + nm_, sub))
                    print("round %d: %s%s   [from five-sets %s + member conditions + earlier facts]" % (rnd, "" if v else "NOT ", nm_, [c[3:].replace("_", ",") for c in sub]), flush=True)
        if new < 0: break
    if new <= 0: break
print("lemma chain: %d facts; closed: %s [%.0fs]" % (len([c for c in chain if c[0] != "CONTRADICTION"]), any(c[0] == "CONTRADICTION" for c in chain), time.time()-t0))
