
# search_cover.py -- Fable 5.2, 2026-12-03 (branch session).  NOT part of the proof: finds the case split that prove_branch.py verifies.
# Output: a "cover" = for each parity a list of cases (arc, cube, bits):  "under the cube (some fixed brackets), the three-fan total of the
# arc is one short of its maximum, provable by the abstract chain with these position bits".  The cases must cover every fixed configuration
# with FIX = 2.  Method: counterexample-guided.  (1) take a fixed configuration phi with FIX = 2 not yet covered (7-point model);
# (2) "copy" formulation of the abstract chain of an arc: one copy of all variables per edge, neighbours tied on the chosen position bits,
#     fixed brackets constrained only where assumed; total demanded >= the arc maximum; UNSAT at EVERY length n in ns separately;
# (3) shrink phi to a deletion-minimal cube keeping (2); if neither arc is short with the current bits, add position bits (minimal core).
# Usage: python3 -I search_cover.py out.json [seed]
import itertools, random, sys, os, json, time, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tchain as tc, chain3 as c3
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
FOURS, TRIPLES, ROWS3 = c3.FOURS, c3.TRIPLES, c3.ROWS3
def shifted(cl, off): return [[(abs(l) + off) * (1 if l > 0 else -1) for l in c] for c in cl]
def arc_instance(n, arc):
    o = 2 if n % 2 == 0 else 1
    return (n + o + 7, n + 4) if arc == 1 else (n + o + 7, o + 4)
def arc_groups(V, t, arc):
    pts = c3.arc_points(V, t, arc); return pts, [(pts[0],)] + [(pts[i], pts[i + 1]) for i in range(len(pts) - 1)] + [(pts[-1],)]
def step_E(V, t, grp, edge):
    E = tc.Enc(V, t); F = set(E.F7); E.relations(F); E.relations(F | set(grp)); L = c3.lab(V, t)
    sl = [E.slot(u, j) for (u, j) in c3.edge_slots(V, t, edge)]
    for fo in FOURS: E.var([L[a] for a in fo])
    for p in grp:
        for tr in TRIPLES: E.var([L[a] for a in tr] + [p])
    return E, sl
class Copies:
    """abstract chain of one arc at one length n, total >= K; selectors: psel[triple] ties a position bit between neighbouring copies;
    pos[four] / neg[four] force a fixed bracket true / false in every copy"""
    def __init__(self, arc, n, K):
        self.cl = []; self.nv = 0; self.pos = {}; self.neg = {}; self.psel = {}
        for fo in FOURS: self.nv += 1; self.pos[fo] = self.nv; self.nv += 1; self.neg[fo] = self.nv
        for tr in TRIPLES: self.nv += 1; self.psel[tr] = self.nv
        V, t = arc_instance(n, arc); pts, groups = arc_groups(V, t, arc); edges = c3.arc_edges(V, t, arc); L = c3.lab(V, t)
        assert len(pts) == n and len(groups) == len(edges) == n + 1
        maps = []; lits = []; nterms = 0
        for grp, e in zip(groups, edges):
            E, sl = step_E(V, t, grp, e); off = self.nv; self.cl += shifted(E.cl, off); self.nv += E.nv; maps.append((E, off))
            for p, m in sl: lits += [p + off, -(m + off)]; nterms += 1
            for fo in FOURS:
                x = E.var([L[a] for a in fo]) + off; self.cl += [[-self.pos[fo], x], [-self.neg[fo], -x]]
        for i in range(n):
            (E1, o1), (E2, o2) = maps[i], maps[i + 1]; p = pts[i]
            for tr in TRIPLES:
                x = E1.var([L[a] for a in tr] + [p]) + o1; y = E2.var([L[a] for a in tr] + [p]) + o2; s = self.psel[tr]
                self.cl += [[-s, -x, y], [-s, x, -y]]
        c = CardEnc.atleast(lits=lits, bound=K + nterms, top_id=self.nv, encoding=EncType.seqcounter); self.cl += c.clauses
        self.S = Solver(name='cadical195', bootstrap_with=self.cl)
class Multi:
    def __init__(self, arc, ns): self.parts = [Copies(arc, n, c3.tgt(n)) for n in ns]; self.A = self.parts[0]
    def qs(self, Q): return [self.A.psel[tuple(tr)] for tr in Q]
    def tr(self, phi): return [self.A.pos[FOURS[abs(l) - 1]] if l > 0 else self.A.neg[FOURS[abs(l) - 1]] for l in phi]
    def back(self, sels):
        inv = {}
        for i, fo in enumerate(FOURS): inv[self.A.pos[fo]] = i + 1; inv[self.A.neg[fo]] = -(i + 1)
        return [inv[s] for s in sels]
    def unsat_all(self, assume):
        core = set()
        for P in self.parts:
            if P.S.solve(assumptions=assume): return None
            core |= set(P.S.get_core())
        return core
    def shrink(self, keep, cand, rng, tries):
        if self.unsat_all(keep + cand) is None: return None
        best = None
        for _ in range(tries):
            order = list(cand); rng.shuffle(order); cs = self.unsat_all(keep + order); core = [l for l in order if l in cs]
            for l in list(core):
                if l not in core: continue
                trial = [x for x in core if x != l]; cs = self.unsat_all(keep + trial)
                if cs is not None: core = [x for x in trial if x in cs]
            if best is None or len(core) < len(best): best = core
        return best
    def cube(self, Q, phi, rng, tries):
        r = self.shrink(self.qs(Q), self.tr(phi), rng, tries); return None if r is None else self.back(r)
    def more_bits(self, Q, phi, rng, tries):
        inv = {v: k for k, v in self.A.psel.items()}; rest = [self.A.psel[tr] for tr in TRIPLES if tr not in [tuple(q) for q in Q]]
        r = self.shrink(self.qs(Q) + self.tr(phi), rest, rng, tries); return None if r is None else [inv[x] for x in r]
    def fewer_bits(self, Q, cube, rng, tries):
        inv = {v: k for k, v in self.A.psel.items()}
        r = self.shrink(self.tr(cube), self.qs(Q), rng, tries); return None if r is None else [inv[x] for x in r]
def fix_solver():
    """7-point model with FIX >= 2; variables 1..35 = the fixed brackets in the order of FOURS"""
    V, t = 11, 6; E = tc.Enc(V, t); E.relations(set(E.F7)); L = c3.lab(V, t); lits = []
    sl = [E.slot(u, j) for e in c3.FIX_EDGES(V, t) for (u, j) in c3.edge_slots(V, t, e)]
    for p, m in sl: lits += [p, -m]
    c = CardEnc.atleast(lits=lits, bound=2 + len(sl), top_id=E.nv, encoding=EncType.seqcounter); nv = max(E.nv, c.nv)
    cl = shifted(E.cl + c.clauses, 35)
    for i, fo in enumerate(FOURS):
        x = E.var([L[a] for a in fo]) + 35; cl += [[-(i + 1), x], [i + 1, -x]]
    return Solver(name='cadical195', bootstrap_with=cl)
def search(parity, seed, ns=None, tries=4, log=print):
    ns = ns or ((2, 4, 6, 8, 10) if parity == 'even' else (1, 3, 5, 7, 9)); rng = random.Random(seed)
    SF = fix_solver(); A = {a: Multi(a, ns) for a in (1, 2)}; Q = {a: list(ROWS3) for a in (1, 2)}; cubes = []
    while SF.solve():
        mdl = SF.get_model(); phi = [mdl[i] for i in range(35)]
        cs = {a: A[a].cube(Q[a], phi, rng, tries) for a in (1, 2)}
        if cs[1] is None and cs[2] is None:
            mb = {a: A[a].more_bits(Q[a], phi, rng, tries) for a in (1, 2)}
            if mb[1] is None and mb[2] is None: return {'status': 'FAIL', 'phi': phi}
            a = min((a for a in (1, 2) if mb[a] is not None), key=lambda a: len(mb[a])); Q[a] += mb[a]; log('  add bits arc', a, mb[a]); continue
        a, c = min(((a, c) for a, c in cs.items() if c is not None), key=lambda x: len(x[1]))
        cubes.append((a, sorted(c, key=abs))); SF.add_clause([-l for l in c])
    cases = []
    for a, c in cubes:
        bits = A[a].fewer_bits(Q[a], c, rng, tries); cube = [[list(FOURS[abs(l) - 1]), 1 if l > 0 else -1] for l in c]
        # the bits must also give the all-lengths identity; otherwise fall back to the full bit set of the arc
        for B in (bits, Q[a]):
            T = c3.arc_tables(21, 10, a, [tuple(x) for x in B], [(tuple(f), s) for f, s in cube]); r = c3.all_lengths(T, parity, 1)
            if r['ok']: break
        cases.append({'arc': a, 'cube': cube, 'bits': [list(x) for x in B], 'pumping_ok': r['ok'], 'k0': r.get('k0')})
    return {'status': 'OK', 'parity': parity, 'seed': seed, 'ns': list(ns), 'Q': {str(a): [list(x) for x in Q[a]] for a in Q}, 'cases': cases}
if __name__ == '__main__':
    out = sys.argv[1]; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0; t0 = time.time()
    C = {p: search(p, seed) for p in ('even', 'odd')}
    C['seconds'] = round(time.time() - t0, 1); json.dump(C, open(out, 'w'), indent=1)
    for p in ('even', 'odd'): print(p, C[p]['status'], len(C[p].get('cases', [])), 'cases; all pumping ok:', all(x['pumping_ok'] for x in C[p].get('cases', [])))
