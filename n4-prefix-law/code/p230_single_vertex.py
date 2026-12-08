# P230 reproduction (2026-12-06): the mixed-sign problem on C(V,4) at ONE vertex, all 3-term GP relations.
# Needs: python-sat, and p226_cyclic_colouring.py + p229_edge_king.py in the same folder.
# Run: python p230_single_vertex.py   (about 3-4 min)
# Encoding: chi literal per 4-set (chi(t) = var[sorted t] * perm_sign(t)); GP clauses copied from fold.py (via p229);
# for each facet G of C(V,4) avoiding v = 0, p_G -> "positive sink" and "negative sink" -> n_G (one direction each, which is
# sound for the lower-bound constraint sum p - sum n >= t); seqcounter cardinality.
import itertools, sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p226_cyclic_colouring import cyclic_facets, orient
from p229_edge_king import chi_factory, gp_clauses
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def D(V): k = (V - 3) // 2; return k * (k + 1) // 2

def setup(V, gp=True):
    F = cyclic_facets(V); eps = orient(F); var, chi = chi_factory(range(V))
    return F, eps, var, chi, (gp_clauses(range(V), chi) if gp else [])

def sink_vars(cells, chi, eps, top, cl, v=0):
    """cells (i, j) = facet {i, i+1, j, j+1}; returns literal lists (p, -n) per cell."""
    lits = []
    for (i, j) in cells:
        G = tuple(sorted((i, i + 1, j, j + 1))); e = eps[G]
        H = [chi(G[:a] + (v,) + G[a + 1:]) for a in range(4)]
        top += 1; p = top; top += 1; n = top
        cl.append([-p, chi(G) * e]); cl += [[-p, -e * h] for h in H]          # p -> positive sink
        cl.append([n, chi(G) * e] + [-(e * h) for h in H])                      # negative sink -> n
        lits += [p, -n]
    return lits, top

def staircase(V): return [(i, j) for i in range(1, V) for j in range(i + 2, V - 1)]

def max_signed(V, cells, gp=True):
    F, eps, var, chi, cl = setup(V, gp); cl = list(cl)
    lits, top = sink_vars(cells, chi, eps, len(var), cl); n = len(cells); best = None
    for t in range(-n, n + 1):
        enc = CardEnc.atleast(lits=lits, bound=t + n, top_id=top, encoding=EncType.seqcounter)
        with Cadical153(bootstrap_with=cl + enc.clauses) as so:
            if not so.solve(): return best
        best = t
    return best

def frontier(V, split=2):
    """For each a: max B = signed sinks in rows > split, given A = signed sinks in rows <= split is >= a."""
    F, eps, var, chi, cl = setup(V); cl = list(cl)
    cA = [c for c in staircase(V) if c[0] <= split]; cB = [c for c in staircase(V) if c[0] > split]
    LA, top = sink_vars(cA, chi, eps, len(var), cl); LB, top = sink_vars(cB, chi, eps, top, cl); out = []
    for a in range(0, len(cA) + 1):
        eA = CardEnc.atleast(lits=LA, bound=a + len(cA), top_id=top, encoding=EncType.seqcounter); t2 = max(top, eA.nv)
        best = None
        for b in range(-len(cB), len(cB) + 1):
            eB = CardEnc.atleast(lits=LB, bound=b + len(cB), top_id=t2, encoding=EncType.seqcounter)
            with Cadical153(bootstrap_with=cl + eA.clauses + eB.clauses) as so:
                if not so.solve(): break
            best = b
        if best is None: break
        out.append((a, best))
    return out

def vertex_core(V, target):
    """Selector per vertex v for 'M_4(v) >= target'; returns a deletion-minimal UNSAT set of vertices (or None if SAT)."""
    F, eps, var, chi, cl = setup(V); cl = list(cl); top = len(var); sel = {}
    for v in range(V):
        top += 1; s = top; sel[s] = v
        cells = [G for G in F if v not in G]; lits = []
        for G in cells:
            e = eps[G]; H = [chi(G[:a] + (v,) + G[a + 1:]) for a in range(4)]
            top += 1; p = top; top += 1; n = top
            cl.append([-p, chi(G) * e]); cl += [[-p, -e * h] for h in H]
            cl.append([n, chi(G) * e] + [-(e * h) for h in H]); lits += [p, -n]
        enc = CardEnc.atleast(lits=lits, bound=target + len(cells), top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv); cl += [c + [-s] for c in enc.clauses]
    with Cadical153(bootstrap_with=cl) as so:
        if so.solve(assumptions=list(sel)): return None
        core = list(so.get_core()); i = 0
        while i < len(core):
            t = core[:i] + core[i + 1:]
            if not so.solve(assumptions=t): core = t
            else: i += 1
    return sorted(sel[s] for s in core)

if __name__ == "__main__":
    print("1. single vertex, max M_4(0):  V, D(V), with all GP, without GP")
    for V in range(7, 13):
        print(f"   V={V}: D={D(V)}  GP: {max_signed(V, staircase(V))}  no GP: {max_signed(V, staircase(V), gp=False)}", flush=True)
    print("2. rows (facets through edge {i,i+1}) and row pairs, with all GP:  (i, L, row max, row-pair max, ceil(L/2))")
    for V in (10, 11, 12):
        out = []
        for i in range(1, V - 4):
            r1 = [(i, j) for j in range(i + 2, V - 1)]; r2 = [(i + 1, j) for j in range(i + 3, V - 1)]
            if len(r1) >= 2: out.append((i, len(r1), max_signed(V, r1), max_signed(V, r1 + r2), math.ceil(len(r1) / 2)))
        print(f"   V={V}: {out}", flush=True)
    print("3. first r rows, r = 1, 2, ...")
    for V in (10, 11, 12):
        print(f"   V={V}: D={D(V)}  {[max_signed(V, [c for c in staircase(V) if c[0] <= r]) for r in range(1, V - 3)]}", flush=True)
    print("4. trade-off rows 1-2 (A) vs the rest (B): pairs (a, max B given A >= a); b = floor((V-3)/2)")
    for V in (10, 11, 12):
        print(f"   V={V}: D={D(V)} b={(V-3)//2} D(V-2)={D(V-2)}  {frontier(V)}", flush=True)
    print("5. P230 proper: minimal vertex core of 'M_4(v) >= D(V)+1' (selectors on all vertices); control at D(V)")
    for V in (8, 10):
        print(f"   V={V}: core at D+1: {vertex_core(V, D(V) + 1)}   at D (expect None = SAT): {vertex_core(V, D(V))}", flush=True)
