# Referee B6 extra: two full pairs around one column, rung 3, all GP, first column 8, V = 8 + len + 1 (and V + 1).
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc, sys_allgp, word_sat
for w in ([3,3,None,3,3], [3,3,-3,3,3], [3,3,-2,3,3], [3,3,-1,3,3], [3,3,0,3,3], [3,3,None,3,2], [3,3,-1,3,2], [3,3,0,3,2], [2,3,0,3,3], [3,3,0,3,1], [3,3,1,3,1], [3,3,1,3,2], [3,3,1,1,3,3]):
    out = []
    for extra in (0, 1):
        e = Enc(); sys_allgp(e, 8 + len(w) + 1 + extra); out.append('SAT' if word_sat(e, 6, 8, w) else 'UNSAT')
    print(''.join('x' if x is None else (str(x) if x >= 0 else f'({x})') for x in w), out, flush=True)
