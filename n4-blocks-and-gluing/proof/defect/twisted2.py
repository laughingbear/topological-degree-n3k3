# twisted2.py -- P137: twisted.py + optional 6th argument: 'noR' drops ALL (R) (GP only); 'noRA' drops only (R) on 5-sets containing a point of A; 'RinF' keeps (R) only inside F_B.
# twisted.py -- P137 (2026-12-04, Opus 5.5): max_T(B | A first) = max over chi of the B-fans' slot sum, with B's twists N_u = A + (B before u),
# subject to B's own transfer windows F_B u {j, j+1} ((R) meeting B and GP pair meeting B inside each window; no other relations).
# Then the GLUING INEQUALITY  max_T(A u B, order A then B) <= max_T(A) + max_T(B | A first)  holds exactly (A's fans are untouched; every relation used by
# either piece is a relation of U's transfer family, whose windows F_U u {j,j+1} contain F_A u {j,j+1} and F_B u {j,j+1}; pairs meeting A or B meet U).
# Usage: python3 twisted.py out.jsonl V A B [mode]   mode: twisted (default) | alone (B's fans with twists B-before-u only = max_T(B), a control)
import sys, json, time
import tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
out, V = sys.argv[1], int(sys.argv[2]); A = tuple(int(x) for x in sys.argv[3].split(',')); B = tuple(int(x) for x in sys.argv[4].split(','))
mode = sys.argv[5] if len(sys.argv) > 5 else "twisted"; NOR = len(sys.argv) > 6 and sys.argv[6] == "noR"; NORA = len(sys.argv) > 6 and sys.argv[6] == "noRA"; RF = len(sys.argv) > 6 and sys.argv[6] == "RinF"; t0 = time.time()
order = (A + B) if mode == 'twisted' else B
E = tp.Enc(V, order); E.U = set(B)                                   # relations: pairs / 5-sets meeting B
FB = sorted({(x+d) % V for x in B for d in (-1, 0, 1)})
if NOR:
    E.add_R = lambda Q: None                                         # GP only
if RF:                                                               # (R) only on 5-sets inside F_B; GP in all windows
    _addR2 = E.add_R; FS = set(FB)
    E.add_R = lambda Q: _addR2(Q) if set(Q) <= FS else None
if NORA:                                                             # drop only (R) on 5-sets containing a point of A (the ones reorientation at A breaks)
    _addR = E.add_R; AS = set(x % V for x in A)
    E.add_R = lambda Q: None if set(Q) & AS else _addR(Q)
for j in range(V): E.relations(set(FB) | {j, (j+1) % V})
T = [(u, (u+i) % V) for u in B for i in range(2, V-2)]; L = []
for (u, j) in T: p, m = E.slot(u, j); L += [-p, m]
tot = ITotalizer(lits=L, ubound=len(L), top_id=E.nv); S = Solver(name='cadical195', bootstrap_with=E.cl + tot.cnf.clauses)
def sat(K):
    k = len(T) - K
    return S.solve(assumptions=[-tot.rhs[k]]) if 0 <= k < len(L) else (k >= len(L))
b = (V - 3) // 2; h = len(B); K = h * b + 2
while not sat(K): K -= 1
rec = dict(V=V, A=A, B=B, mode=mode, noR=NOR, noRA=NORA, RinF=RF, b=b, max=K, alone_B3=2*b-2, sec=round(time.time()-t0, 1))
print(json.dumps(rec), flush=True); open(out, 'a').write(json.dumps(rec) + '\n')
