# P308: direct SAT test of one gain word w at rung 3 (R = 6): the real 7-column system (P307 labelled clauses, no fixed columns) plus
# exact column gains, with cell states defined by equivalences: sp <-> (G and no sub), sn <-> (not G and every sub).  UNSAT = word refuted.
import sys, time, json
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import p307_lazy as Z
def build(w, R=6):
    cols = [None] * len(w); cls, var, lit, f, c0, cell = Z.labelled(R, cols, {}); cl = [c for c, lab in cls]; nv = len(var); SP = {}; SN = {}
    for ci in range(len(w)):
        for r in range(1, R + 1):
            gl, subs = cell(r, ci); sp, sn = nv + 1, nv + 2; nv += 2; SP[(ci, r)] = sp; SN[(ci, r)] = sn
            cl.append([gl, -sp]); cl += [[-x, -sp] for x in subs]; cl.append([-gl] + subs + [sp])
            cl.append([-gl, -sn]); cl += [[x, -sn] for x in subs]; cl.append([gl] + [-x for x in subs] + [sn])
    for ci, g in enumerate(w):
        lits = [SP[(ci, r)] for r in range(1, R + 1)] + [-SN[(ci, r)] for r in range(1, R + 1)]
        enc = CardEnc.equals(lits, bound=g + R, top_id=nv, encoding=EncType.totalizer); nv = max(nv, enc.nv); cl += enc.clauses
    return cl, nv, var, SP, SN
if __name__ == "__main__":
    w = [int(x) for x in sys.argv[1]]; t0 = time.time(); cl, nv, var, SP, SN = build(w)
    so = Cadical153(bootstrap_with=cl); print(f"{sys.argv[1]}: vars {nv}, clauses {len(cl)}, built {time.time()-t0:.1f}s", flush=True)
    r = so.solve(); print(f"{sys.argv[1]}: {'SAT (REALISABLE!)' if r else 'UNSAT'} [{time.time()-t0:.1f}s]", flush=True)
    if r:
        m = set(l for l in so.get_model() if l > 0)
        print(' '.join(''.join('+' if SP[(c, r)] in m else ('-' if SN[(c, r)] in m else '.') for r in range(1, 7)) for c in range(len(w))))
