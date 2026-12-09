# P305: survey of "full, x, full" over ALL full outer columns (gap index g = 0..j: rows 1,3,..,2g-1, 2g+2,..,2j; g = 0 is A, g = j is B).
# For every (g, g') and every pair i < i2 of rows that are free in both outer columns:
#   A = form-A gap statement UNSAT (rows i+1, i2-1 of the middle column not - sinks);  B = form-B (no sink strictly between) UNSAT;
#   a / b = step (a) at i / step (b) at i2 by failed literal;  K = the section-3 skeleton (two triples + plane {0,c2}) alone is UNSAT.
import sys, itertools, time, json
from pysat.solvers import Cadical153
import p302_patterns as P, p303_farpair as F, p305_outer as O
def build(R, first, third, keep=None):
    c0, var, lit, f = F.setup(R); cl = []; seen = set()
    for c in (c0, c0+1, c0+2):
        for six in P.sixes_of(R, c, True):
            for sig in itertools.combinations(sorted(six), 2):
                rest = tuple(x for x in sorted(six) if x not in sig)
                if (sig, rest) in seen: continue
                seen.add((sig, rest))
                if keep is None or keep(six, sig, rest): cl += F.gp_cl(lit, sig, rest)
    ass = []
    for ci, X in ((0, first), (2, third)):
        for r, s in enumerate(X, 1):
            G, subs = F.cellsubs(r, c0 + ci)
            if s == 1: ass += [lit(G)] + [-lit(x) for x in subs]
            else: cl.append([lit(G)] + [-lit(x) for x in subs]); cl.append([-lit(G)] + [lit(x) for x in subs])
    return cl, ass, lit, c0, len(var)
def cell(lit, c0, r): G, subs = F.cellsubs(r, c0 + 1); return lit(G), [lit(x) for x in subs]
def survey(R, skeleton=True):
    FP = O.fulls(R); j = R // 2; out = {}; t = time.time(); tot = collections.Counter()
    for g, first in enumerate(FP):
        for g2, third in enumerate(FP):
            free = [r for r in range(1, R+1) if first[r-1] == 0 and third[r-1] == 0]
            pairs = [(i, i2) for i, i2 in itertools.combinations(free, 2) if i2 - i >= 2]
            if not pairs: continue
            cl, ass0, lit, c0, nv = build(R, first, third); c1, c2, c3 = c0+1, c0+2, c0+3; nn = {}; npz = {}
            for r in range(1, R+1):
                gl, subs = cell(lit, c0, r); nv += 1; nn[r] = nv; cl.append([gl] + [-x for x in subs] + [-nv]); nv += 1; npz[r] = nv; cl.append([-gl] + subs + [-nv])
            so = Cadical153(bootstrap_with=cl); sk = lambda r: (lambda gl, subs: [gl] + [-x for x in subs])(*cell(lit, c0, r))
            for i, i2 in pairs:
                ass = ass0 + sk(i) + sk(i2); fa = [nn[i+1], nn[i2-1]]; fb = [x for r in range(i+1, i2) for x in (nn[r], npz[r])]
                ga = -lit((0, i+2, c1, c2)); gb = lit((0, i2-1, c1, c2))
                sa = not so.propagate(assumptions=ass0 + sk(i) + [nn[i+1], -ga])[0]; sb = not so.propagate(assumptions=ass0 + sk(i2) + [nn[i2-1], -gb])[0]
                rec = {"a": sa, "b": sb}
                out[f"{g},{g2}:{i},{i2}"] = rec
            for i, i2 in pairs:
                ass = ass0 + sk(i) + sk(i2); rec = out[f"{g},{g2}:{i},{i2}"]
                rec["A"] = not so.solve(assumptions=ass + [nn[i+1], nn[i2-1]]); rec["B"] = not so.solve(assumptions=ass + [x for r in range(i+1, i2) for x in (nn[r], npz[r])])
            so.delete()
            if skeleton:
                for i, i2 in pairs:
                    T1 = {0, i, i+1, i+2}; T2 = {0, i2-1, i2, i2+1}; V = {i, i+1, i+2, i2-1, i2, i2+1}; cols = {c0, c1, c2, c3}
                    def keep(six, sig, rest):
                        rowsS = set(six) - cols; rc = set(rest) & cols
                        return rowsS <= T1 or rowsS <= T2 or (set(sig) == {0, c2} and (set(rest) - cols) <= V and len(rc) <= 1 and rc <= {c1, c3})
                    cl2, a2, lit2, _, _ = build(R, first, third, keep)
                    for r in (i+1, i2-1): gl, subs = cell(lit2, c0, r); cl2.append([gl] + [-x for x in subs])
                    s2 = Cadical153(bootstrap_with=cl2); out[f"{g},{g2}:{i},{i2}"]["K"] = not s2.solve(assumptions=a2 + sk(i) + sk(i2)); s2.delete()
            for i, i2 in pairs:
                r = out[f"{g},{g2}:{i},{i2}"]; key = ("A" if r["A"] else "-") + ("B" if r["B"] else "-") + ("a" if r["a"] else "-") + ("b" if r["b"] else "-") + ("K" if r.get("K") else "-")
                tot[key] += 1; r["key"] = key
    print(f"R={R}: {len(out)} pairs over {(j+1)**2} outer combinations [{time.time()-t:.0f}s]; classes (A B a b K): {dict(tot)}", flush=True)
    json.dump(out, open(f"p305_survey_R{R}.json", "w")); return out
import collections
if __name__ == "__main__":
    for a in sys.argv[1:]:
        out = survey(int(a))
        bad = collections.defaultdict(list)
        for k, r in out.items():
            if r["key"] != "ABabK": bad[r["key"]].append(k)
        for key, ks in sorted(bad.items()): print(f"   {key}: {len(ks)}: {' '.join(ks[:40])}")
