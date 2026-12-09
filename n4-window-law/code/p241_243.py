# Shipped copy for n4-rung3-lock: only rel_clauses (and two small helpers) are used by cert/p287g_closure.py;
# the P241-P243 experiment (main block) and its imports p238b_e2p / p240_cross_pairs are removed.
import sys, os, itertools, time, random, json
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p230_single_vertex as P
from p226_cyclic_colouring import cyclic_facets, orient
from p229_edge_king import chi_factory
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def rel_clauses(chi, sig, q):
    a_, b_, c_, d_ = q
    Lg = [chi(sig+(a_, b_)), chi(sig+(c_, d_)), chi(sig+(a_, c_)), chi(sig+(b_, d_)), chi(sig+(a_, d_)), chi(sig+(b_, c_))]
    out = []
    for bits in itertools.product((0, 1), repeat=6):
        t1 = 1 if bits[0] == bits[1] else -1; t2 = -(1 if bits[2] == bits[3] else -1); t3 = 1 if bits[4] == bits[5] else -1
        if t1 == t2 == t3: out.append([(-l if bt else l) for l, bt in zip(Lg, bits)])
    return out

def base(V):
    b = (V - 3) // 2; F = cyclic_facets(V); eps = orient(F); var, chi = chi_factory(range(V))
    cells = [c for c in P.staircase(V) if c[0] <= 4]; m = (max(i for i, _ in P.staircase(V)) + 1) // 2
    law = b + (b - 1) + (m - 2)
    hard = []; L, top = P.sink_vars(cells, chi, eps, len(var), hard)
    enc = CardEnc.atleast(lits=L, bound=law + 1 + len(cells), top_id=top, encoding=EncType.seqcounter); top = max(top, enc.nv)
    return law, chi, hard + enc.clauses, top

def cells_in(S):
    """staircase cells (i,j) contained in the 6-set S (as 4-subsets)."""
    S = set(S); return [(i, j) for i in range(1, 30) for j in range(i + 2, 30) if {i, i+1, j, j+1} <= S]

