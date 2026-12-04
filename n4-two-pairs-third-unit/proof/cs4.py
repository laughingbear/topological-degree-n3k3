
# cs4.py -- Fable 5.2, 2026-12-03. NOT part of a proof: counterexample-guided search for a two-level cover for two pairs (see chain4.py).
# Case = (arc, parity, k, cube, bits): "under the cube the arc total is <= 2n - k for the lengths tried" (copy formulation of the abstract chain).
# Cover for a pairing pi = (parity of arc 1, parity of arc 2):   FIX >= 2  =>  some k>=1 case holds;
#   FIX >= 3  =>  some k=2 case holds, or a k>=1 case of arc 1 AND a k>=1 case of arc 2 hold.
import itertools, random, sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chain4 as c4
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
FOURS, TRIPLES, ROWS4 = c4.FOURS, c4.TRIPLES, c4.ROWS4
NF = len(FOURS)
def shifted(cl, off): return [[(abs(l) + off) * (1 if l > 0 else -1) for l in c] for c in cl]
def arc_instance(n, arc):
    o = 2 if n % 2 else 3; V = n + o + 8; assert V % 2 == 1
    return (V, n + 4) if arc == 1 else (V, o + 4)
def step_E(V, z, grp, edge):
    E = tp.Enc(V, c4.order(z)); F = set(c4.F8(V, z)); E.relations(F); E.relations(F | set(grp)); L = c4.lab(V, z)
    sl = [E.slot(u, j) for (u, j) in c4.edge_slots(V, z, edge)]
    for fo in FOURS: E.var([L[a] for a in fo])
    for p in grp:
        for tr in TRIPLES: E.var([L[a] for a in tr] + [p])
    return E, sl
class Copies:
    def __init__(self, arc, n, K):
        self.cl = []; self.nv = 0; self.pos = {}; self.neg = {}; self.psel = {}
        for fo in FOURS: self.nv += 1; self.pos[fo] = self.nv; self.nv += 1; self.neg[fo] = self.nv
        for tr in TRIPLES: self.nv += 1; self.psel[tr] = self.nv
        V, z = arc_instance(n, arc); pts = c4.arc_points(V, z, arc); edges = c4.arc_edges(V, z, arc); L = c4.lab(V, z)
        groups = [(pts[0],)] + [(pts[i], pts[i+1]) for i in range(len(pts)-1)] + [(pts[-1],)]
        assert len(pts) == n and len(groups) == len(edges) == n + 1
        maps = []; lits = []; nterms = 0
        for grp, e in zip(groups, edges):
            E, sl = step_E(V, z, grp, e); off = self.nv; self.cl += shifted(E.cl, off); self.nv += E.nv; maps.append((E, off))
            for p, m in sl: lits += [p + off, -(m + off)]; nterms += 1
            for fo in FOURS:
                x = E.var([L[a] for a in fo]) + off; self.cl += [[-self.pos[fo], x], [-self.neg[fo], -x]]
        assert nterms == 4*n + 2
        for i in range(n):
            (E1, o1), (E2, o2) = maps[i], maps[i+1]; p = pts[i]
            for tr in TRIPLES:
                x = E1.var([L[a] for a in tr] + [p]) + o1; y = E2.var([L[a] for a in tr] + [p]) + o2; s = self.psel[tr]
                self.cl += [[-s, -x, y], [-s, x, -y]]
        c = CardEnc.atleast(lits=lits, bound=K + nterms, top_id=self.nv, encoding=EncType.seqcounter); self.cl += c.clauses
        self.S = Solver(name='cadical195', bootstrap_with=self.cl); self.cl = None
class Multi:
    def __init__(self, arc, ns, k): self.parts = [Copies(arc, n, 2*n - k + 1) for n in ns]; self.A = self.parts[0]
    def qs(self, Q): return [self.A.psel[tuple(tr)] for tr in Q]
    def tr(self, phi): return [self.A.pos[FOURS[abs(l)-1]] if l > 0 else self.A.neg[FOURS[abs(l)-1]] for l in phi]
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
        r = self.shrink(self.qs(Q), self.tr(phi), rng, tries); return None if r is None else sorted(self.back(r), key=abs)
    def more_bits(self, Q, phi, rng, tries):
        inv = {v: k for k, v in self.A.psel.items()}; rest = [self.A.psel[tr] for tr in TRIPLES if tr not in [tuple(q) for q in Q]]
        r = self.shrink(self.qs(Q) + self.tr(phi), rest, rng, tries); return None if r is None else [inv[x] for x in r]
    def fewer_bits(self, Q, cube, rng, tries):
        inv = {v: k for k, v in self.A.psel.items()}
        r = self.shrink(self.tr(cube), self.qs(Q), rng, tries); return None if r is None else [inv[x] for x in r]
def fix_solver(level):
    V, z = 21, 10; E = tp.Enc(V, c4.order(z)); E.relations(set(c4.F8(V, z))); L = c4.lab(V, z); lits = []
    sl = [E.slot(u, j) for e in c4.FIX_EDGES(V, z) for (u, j) in c4.edge_slots(V, z, e)]; assert len(sl) == 12
    for p, m in sl: lits += [p, -m]
    c = CardEnc.atleast(lits=lits, bound=level + len(sl), top_id=E.nv, encoding=EncType.seqcounter); nv = max(E.nv, c.nv)
    cl = shifted(E.cl + c.clauses, NF)
    for i, fo in enumerate(FOURS):
        x = E.var([L[a] for a in fo]) + NF; cl += [[-(i+1), x], [i+1, -x]]
    return Solver(name='cadical195', bootstrap_with=cl), nv + NF
def search(st1, st2, seed, out, tries=2, budget=3000, log=lambda *a: print(*a, flush=True)):
    assert (st1 + st2) % 2 == 1
    rng = random.Random(seed); t0 = time.time(); NSa = {a: tuple(st + 2*i for i in range(4)) for a, st in ((1, st1), (2, st2))}
    M = {(a, k): Multi(a, NSa[a], k) for a in (1, 2) for k in (1, 2)}; Q = {key: list(ROWS4) for key in M}
    S2, _ = fix_solver(2); S3, top = fix_solver(3); n_ = {1: top + 1, 2: top + 2}; S3.add_clause([n_[1], n_[2]])
    cases = []; log('built', round(time.time() - t0, 1))
    def add(a, k, cube):
        cases.append({'arc': a, 'k': k, 'cube': cube}); blk = [-l for l in cube]
        S2.add_clause(blk); S3.add_clause(blk if k == 2 else [-n_[a]] + blk)
    def save(status):
        json.dump({'status': status, 'starts': [st1, st2], 'seed': seed, 'ns': {str(a): NSa[a] for a in (1, 2)}, 'seconds': round(time.time() - t0, 1),
                   'Q': {'%d,%d' % key: [list(x) for x in Q[key]] for key in Q},
                   'cases': [{'arc': c['arc'], 'k': c['k'], 'cube': [[list(FOURS[abs(l)-1]), 1 if l > 0 else -1] for l in c['cube']]} for c in cases]}, open(out, 'w'))
    def bits_for(keys, phi):
        mb = {key: M[key].more_bits(Q[key], phi, rng, tries) for key in keys}; mb = {k_: v for k_, v in mb.items() if v is not None}
        if not mb: return False
        key = min(mb, key=lambda k_: len(mb[k_])); Q[key] += mb[key]; log('  add bits', key, mb[key], '->', len(Q[key])); return True
    it = 0
    for level, S in ((3, S3), (2, S2)):
        while S.solve():
            it += 1
            if time.time() - t0 > budget: save('TIMEOUT level %d' % level); return 'TIMEOUT'
            mdl = S.get_model(); phi = [mdl[i] for i in range(NF)]
            if level == 3:
                c2 = {a: M[(a, 2)].cube(Q[(a, 2)], phi, rng, tries) for a in (1, 2)}; c2 = {a: c for a, c in c2.items() if c is not None}
                if c2: a = min(c2, key=lambda a: len(c2[a])); add(a, 2, c2[a])
                else:
                    c1 = {a: M[(a, 1)].cube(Q[(a, 1)], phi, rng, tries) for a in (1, 2)}
                    if c1[1] is not None and c1[2] is not None: add(1, 1, c1[1]); add(2, 1, c1[2])
                    elif not bits_for([(1, 2), (2, 2)] + [(a, 1) for a in (1, 2) if c1[a] is None], phi): save('FAIL level 3'); json.dump(phi, open(out + '.failphi', 'w')); return 'FAIL'
            else:
                c1 = {a: M[(a, 1)].cube(Q[(a, 1)], phi, rng, tries) for a in (1, 2)}; c1 = {a: c for a, c in c1.items() if c is not None}
                if c1: a = min(c1, key=lambda a: len(c1[a])); add(a, 1, c1[a])
                elif not bits_for([(1, 1), (2, 1)], phi): save('FAIL level 2'); json.dump(phi, open(out + '.failphi', 'w')); return 'FAIL'
            if it % 25 == 0: save('RUNNING level %d' % level); log(it, 'level', level, 'cases', len(cases), 'k2', sum(c['k'] == 2 for c in cases), round(time.time() - t0, 1))
    save('OK'); log('OK', len(cases), 'cases', round(time.time() - t0, 1)); return 'OK'
if __name__ == '__main__':
    print(search(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[4]) if len(sys.argv) > 4 else 0, sys.argv[3], budget=int(sys.argv[5]) if len(sys.argv) > 5 else 3000), flush=True)
