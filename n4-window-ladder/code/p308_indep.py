# P308: INDEPENDENT encoding of the word test (no cardinality library): cell-state variables sp, sn, sz with
#   sp <-> (G and no sub), sn <-> (not G and every sub), sz <-> (not sp and not sn)   [states exhaustive and exclusive]
#   and, per column, one clause forbidding each of the 3^6 state rows whose gain (#+ - #-) differs from w[c].
# Writes DIMACS p308/cnf/w{word}.cnf; solves with Glucose 4 (a different solver from the CaDiCaL run) emitting a DRAT proof to
# p308/cnf/w{word}.drat; the proof is then checked by drat-trim (tools/drat-trim).
import sys, itertools, os, time
from pysat.solvers import Glucose4
import p307_lazy as Z
def build(w, R=6):
    cls, var, lit, f, c0, cell = Z.labelled(R, [None] * len(w), {}); cl = [list(c) for c, lab in cls]; nv = len(var); S = {}
    for ci in range(len(w)):
        for r in range(1, R + 1):
            gl, subs = cell(r, ci); sp, sn, sz = nv + 1, nv + 2, nv + 3; nv += 3; S[(ci, r)] = (sp, sn, sz)
            cl.append([gl, -sp]); cl += [[-x, -sp] for x in subs]; cl.append([-gl] + subs + [sp])
            cl.append([-gl, -sn]); cl += [[x, -sn] for x in subs]; cl.append([gl] + [-x for x in subs] + [sn])
            cl += [[sp, sn, sz], [-sp, -sn], [-sp, -sz], [-sn, -sz]]
    for ci, g in enumerate(w):
        for row in itertools.product((1, -1, 0), repeat=R):
            if sum(row) == g: continue
            cl.append([-S[(ci, r)][0 if s == 1 else (1 if s == -1 else 2)] for r, s in enumerate(row, 1)])
    return cl, nv, S
if __name__ == "__main__":
    OUT = os.environ.get("P308_OUT", "p308/cnf"); os.makedirs(OUT, exist_ok=True)
    for word in sys.argv[1:]:
        w = [int(x) for x in word]; t0 = time.time(); cl, nv, S = build(w); fn = f"{OUT}/w{word}"
        with open(fn + ".cnf", "w") as fh:
            fh.write(f"p cnf {nv} {len(cl)}\n"); fh.writelines(' '.join(map(str, c)) + " 0\n" for c in cl)
        so = Glucose4(bootstrap_with=cl, with_proof=True); r = so.solve()
        if not r: open(fn + ".drat", "w").writelines(l + "\n" for l in so.get_proof())
        print(word, "SAT" if r else "UNSAT", f"[{time.time()-t0:.1f}s]", flush=True); so.delete()
