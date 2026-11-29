"""Is Lemma A attained?  Are claims 2/3 sharp on REAL maps?  Exact evaluation of (a) the cyclic optimum (odd V),
(b) the cyclic optimum on V+1 vertices with one vertex deleted (even V).  Integer maps = round(1e9 * trig map);
for odd V the sign pattern of the true trig map was certified in t08; for even V the statement is about the integer map."""
import sys
sys.path.insert(0, '/home/claude/referee')
from hc import cyc_opt
from ref_core import *
for V in range(7, 21):
    b = (V - 3) // 2
    C = cyc_opt(V) if V % 2 else cyc_opt(V + 1)[:V]
    Ci = [tuple(int(round(x * 10**9)) for x in v) for v in C]
    assert all_minors_nonzero(Ci)
    d, c, a = costs(Ci)
    pc = pair_costs(Ci) if V <= 16 else None
    D = (V - 1) * (V - 3) // 8 if V % 2 else (V - 2) * (V - 4) // 8
    print("V=%2d b=%d %s: deg=%d (D(V)=%d)  max c_j=%d  min a_j=%d max a_j=%d  min over all pairs=%s" % (
        V, b, 'cyclic optimum' if V % 2 else 'cyclic optimum of V+1 minus last vertex', d, D, max(c), min(a), max(a),
        min(pc.values()) if pc else 'not computed'), flush=True)
