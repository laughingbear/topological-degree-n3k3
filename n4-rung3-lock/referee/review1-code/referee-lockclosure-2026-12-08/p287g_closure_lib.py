# P287: explicit closure probe for the rung-3 lock on the six-view-shape system (P271 method).
# Interface at column j: chi(T, j) for the distinct triples T of the six shapes, chi(0,6,7,j); anchor signs chi(A) constant.
# Steps are translation-invariant (eps = +1 on staircase cells), so one fixed column pair J=9 (K=10) serves every column.
# Run: python3 p287g_closure.py phase   (phase: start | step | close)
import sys, os, itertools, time, json, pickle
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p230_single_vertex as P
from p226_cyclic_colouring import cyclic_facets, orient
from p229_edge_king import chi_factory
from p241_243 import rel_clauses
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153, Minisat22

R = 6
SHAPES = [(0,1,2,3),(0,2,3,4),(0,3,4,5),(0,4,5,6),(0,1,3,5),(0,1,5,6)]
TRIPLES = sorted(set(q for A in SHAPES for q in itertools.combinations(A, 3)))
V = 16
eps = orient(cyclic_facets(V)); var, chi = chi_factory(range(V)); NV = len(var)

def iface(j): return [chi(T + (j,)) for T in TRIPLES] + [chi((0, 6, 7, j))]
ANCH = [chi(A) for A in SHAPES]

def column_clauses(word, J):
    """relations of the six shapes + sink defs + gain constraints for columns J..J+len(word)-1"""
    cl = []; top = NV + 10
    for t, ch in enumerate(word):
        c = J + t
        for A in SHAPES:
            S = tuple(sorted(A + (c, c + 1)))
            for sig in itertools.combinations(S, 2): cl += rel_clauses(chi, sig, tuple(y for y in S if y not in sig))
        cells = [(i, c) for i in range(1, R + 1)]
        lits, top = P.sink_vars(cells, chi, eps, top, cl)
        if ch != 'x':
            enc = CardEnc.atleast(lits=lits, bound=int(ch) + len(cells), top_id=top, encoding=EncType.seqcounter); cl += enc.clauses; top = max(top, enc.nv)
    return cl

def enumerate_states(cl, coords, assume=(), cap=10**6):
    so = Cadical153(bootstrap_with=cl); out = set()
    while so.solve(assumptions=list(assume)):
        m = set(so.get_model()); st = tuple(1 if l in m else 0 for l in coords); out.add(st)
        so.add_clause([-l if l in m else l for l in coords])
        if len(out) >= cap: break
    so.delete(); return out

def succ_set(cl, src_coords, dst_coords, anchor, states, t0, label):
    """successors of each state (over src_coords) under the instance cl, projected on dst_coords"""
    out = set(); n = 0
    for st in states:
        assume = [l if b else -l for l, b in zip(ANCH, anchor)] + [l if b else -l for l, b in zip(src_coords, st)]
        so = Minisat22(bootstrap_with=cl); k = 0
        while so.solve(assumptions=assume):
            m = set(so.get_model()); d = tuple(1 if l in m else 0 for l in dst_coords); out.add(d); k += 1
            so.add_clause([-l if l in m else l for l in dst_coords])
        so.delete(); n += 1
        if n % 200 == 0: print(f"    {label}: {n}/{len(states)} sources, {len(out)} successors so far [{time.time()-t0:.0f}s]", flush=True)
    return out

