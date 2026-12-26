# z3 encoding by B390 (own).  Variables: real tau_Q, bool dir_Q (True = F_Q(d) > 0) per quadruple, real t_k per member.
import sys, time, json
from itertools import combinations
import z3
from lib import *

def build(n, members, use_r5=True, track=False, order=None, r5_form="table", fivesets=None):
    """members: list of triangles; order: permutation giving time order (member order[0] first ...); default listed order.
       returns solver, vars"""
    s = z3.Solver()
    quads = list(combinations(range(n), 4))
    tau = {Q: z3.Real("tau_%s" % "_".join(map(str, Q))) for Q in quads}
    dr = {Q: z3.Bool("dir_%s" % "_".join(map(str, Q))) for Q in quads}
    t = [z3.Real("t_%d" % k) for k in range(len(members))]
    labels = {}
    def add(c, name):
        if track:
            p = z3.Bool(name); labels[name] = c; s.assert_and_track(c, p)
        else: s.add(c)
    if use_r5:
        for S in (fivesets if fivesets is not None else combinations(range(n), 5)):
            qs = [tuple(y for y in S if y != S[x]) for x in range(5)]
            if r5_form == "table":
                alts = []
                for dirs, ordr in TYPES:
                    lits = [dr[qs[x]] if dirs[x] > 0 else z3.Not(dr[qs[x]]) for x in range(5)]
                    lits += [tau[qs[ordr[i]]] < tau[qs[ordr[i+1]]] for i in range(4)]
                    alts.append(z3.And(lits))
                c = z3.Or(alts)
            else:
                same = [dr[qs[x]] == dr[qs[x+1]] for x in range(4)]
                amo = z3.And([z3.Or(same[a], same[b]) for a, b in combinations(range(4), 2)])
                s04 = dr[qs[0]] == dr[qs[4]]
                f = z3.And([same[x] == (tau[qs[x]] < tau[qs[x+1]]) for x in range(4)] + [s04 == (tau[qs[0]] < tau[qs[4]])])
                b = z3.And([same[x] == (tau[qs[x]] > tau[qs[x+1]]) for x in range(4)] + [s04 == (tau[qs[0]] > tau[qs[4]])])
                distinct = z3.And([tau[qs[a]] != tau[qs[b]] for a, b in combinations(range(5), 2)])
                c = z3.And(amo, z3.Or(f, b), distinct)
            add(c, "R5_%s" % "_".join(map(str, S)))
    for k, T in enumerate(members):
        for Q, r in member_reqs(tuple(T), n):
            # state at t_k = dir if t_k > tau else -dir ; required r
            c = z3.If(dr[Q], t[k] > tau[Q], t[k] < tau[Q]) if r > 0 else z3.If(dr[Q], t[k] < tau[Q], t[k] > tau[Q])
            v = [x for x in Q if x not in T][0]
            add(c, "M%d_v%d" % (k, v))
    if order is None: order = list(range(len(members)))
    if len(order) > 1:
        add(z3.And([t[order[i]] < t[order[i+1]] for i in range(len(order)-1)]), "ORDER")
    return s, (tau, dr, t, labels)

SIX11 = [(1, 6, 7), (2, 5, 7), (0, 6, 8), (1, 4, 9), (2, 3, 9), (0, 4, 10)]
SIX13 = [(1, 6, 7), (2, 5, 8), (0, 6, 9), (1, 4, 10), (2, 3, 11), (0, 4, 12)]

if __name__ == "__main__":
    for name, n, mem in (("SIX11", 11, SIX11), ("SIX13", 13, SIX13)):
        if len(sys.argv) > 1 and name not in sys.argv[1:]: continue
        for use_r5, form in ((False, "-"), (True, "table"), (True, "compact")):
            t0 = time.time()
            s, _ = build(n, mem, use_r5=use_r5, r5_form=form)
            s.set("timeout", 240000)
            r = s.check()
            print("%s n=%d  R4%s (R5 form: %s): %s  [%.1fs]" % (name, n, "+R5" if use_r5 else " only", form, r, time.time()-t0), flush=True)
