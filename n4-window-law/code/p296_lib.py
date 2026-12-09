# P296 (2026-12-08, Opus 5.5): CEGAR search for a sign-determined (O,E) potential on ONE column window (no chain).
# window2() = rung-2 R(V) window; window3() = rung-3 F_R + the two P293 sets. cegar(win, S, j) -> VALID / NO POTENTIAL / UNDECIDED.
# NO POTENTIAL is a certificate (a runaway cycle among real windows glued on S-patterns); VALID = no violating window exists (SAT UNSAT).
# Usage: import p296_lib as L; L.cegar(L.window2(), L.names_to_sets(['012J','023J','034J','045J','0234','234J','024J']), 2)
import itertools, time, collections
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
J, K = 10, 11
def psign(t):
    inv = sum(1 for a in range(len(t)) for b in range(a+1, len(t)) if t[a] > t[b]); return 1 if inv % 2 == 0 else -1
def full(vs): return list(itertools.combinations(sorted(vs), 4))
def nm(S): return ''.join('J' if v == J else ('K' if v == K else str(v)) for v in S)
def names_to_sets(ns): return [tuple(J if ch == 'J' else int(ch) for ch in n) for n in ns]
class Window:
    def __init__(self, pts, gp_sets, rows):
        self.pts = sorted(pts); self.var = {S: i+1 for i, S in enumerate(itertools.combinations(self.pts, 4))}
        self.nv = len(self.var); self.rows = rows; self.cl = []; seen = set()
        for six in gp_sets:
            for sig in itertools.combinations(sorted(six), 2):
                rest = [x for x in sorted(six) if x not in sig]; key = (sig, tuple(rest))
                if key in seen: continue
                seen.add(key); a, b, c, d = rest
                L = [self.lit(sig+(a,b)), self.lit(sig+(c,d)), self.lit(sig+(a,c)), self.lit(sig+(b,d)), self.lit(sig+(a,d)), self.lit(sig+(b,c))]
                for bits in itertools.product((0,1), repeat=6):
                    t1 = 1 if bits[0]==bits[1] else -1; t2 = -(1 if bits[2]==bits[3] else -1); t3 = 1 if bits[4]==bits[5] else -1
                    if t1 == t2 == t3: self.cl.append([(-l if bt else l) for l, bt in zip(L, bits)])
        self.cells = [(i, i+1, J, K) for i in range(1, rows+1)]; self.glits = []
        for G in self.cells:
            p = self.new(); n = self.new(); subs = [G[:a] + (0,) + G[a+1:] for a in range(4)]
            self.cl.append([-p, self.lit(G)]); [self.cl.append([-p, -self.lit(s)]) for s in subs]
            self.cl.append([self.lit(G)] + [-self.lit(s) for s in subs] + [n]); self.glits += [p, -n]
    def new(self): self.nv += 1; return self.nv
    def lit(self, t): return self.var[tuple(sorted(t))] * psign(t)
    def chi(self, m, t): return (1 if m[self.var[tuple(sorted(t))]-1] > 0 else -1) * psign(t)
    def gain(self, m):
        w = 0
        for G in self.cells:
            g = self.chi(m, G)
            if all(self.chi(m, G[:a]+(0,)+G[a+1:]) == -g for a in range(4)): w += g
        return w
def cegar(win, S, j, STATE=None, maxit=60, batch=300, tlimit=600, maxpat=40000, verbose=False):
    c = j + 1; Omax, Emax = j - 1, 2*(j - 1); NEG = -100
    Ss = [tuple(x) for x in S]; St = [tuple(K if v == J else v for v in x) for x in S]
    ls = [win.lit(s) for s in Ss]; lt = [win.lit(s) for s in St]
    if STATE:
        lsF = [win.lit(s) for s in STATE]; ltF = [win.lit(tuple(K if v == J else v for v in s)) for s in STATE]
    def pat(m, L): return tuple(1 if (m[abs(l)-1] > 0) == (l > 0) else 0 for l in L)
    def plits(p, L): return [l if b else -l for l, b in zip(L, p)]
    edges = {}; out_e = collections.defaultdict(list); t0 = time.time()
    for it in range(maxit):
        lab = {p: [NEG, 0] for e in edges for p in (e[0], e[1])}; pred = {}
        work = collections.deque(lab.keys()); bad = None
        while work and bad is None:
            ps = work.popleft()
            for (pt, w) in out_e[ps]:
                e = (ps, pt, w); o = lab[ps][1] + 2*w - c; ev = max(0, lab[ps][0] + 2*w - c); ch = False
                if o > lab[pt][0]: lab[pt][0] = o; pred[(pt, 0)] = (e, 1); ch = True
                if ev > lab[pt][1]: lab[pt][1] = ev; pred[(pt, 1)] = (e, 0); ch = True
                if lab[pt][0] > Omax: bad = (pt, 0); break
                if lab[pt][1] > Emax: bad = (pt, 1); break
                if ch: work.append(pt)
        if bad:
            path = []; node = bad
            for _ in range(60):
                if node not in pred: break
                e, comp = pred[node]; path.append(e); node = (e[0], comp)
            path.reverse(); diffs = collections.Counter(); cons = 0
            if STATE:
                for e1, e2 in zip(path, path[1:]):
                    tf = edges[e1][1]; sf = edges[e2][0]; d = [STATE[i] for i in range(len(STATE)) if tf[i] != sf[i]]
                    cons += (len(d) == 0); diffs.update(d)
            return dict(status="NO POTENTIAL", it=it, edges=len(edges), lab=lab, path=path, diffs=diffs, cons=cons)
        if len(lab) > maxpat or time.time() - t0 > tlimit: return dict(status="UNDECIDED", it=it, edges=len(edges), lab=lab)
        so = Cadical153(bootstrap_with=win.cl); nv = [win.nv]
        def fresh(): nv[0] += 1; return nv[0]
        acts = {}
        for m_ in range(-win.rows, win.rows+1):
            a = fresh(); acts[m_] = a
            enc = CardEnc.atleast(win.glits, bound=m_ + win.rows, top_id=nv[0], encoding=EncType.seqcounter); nv[0] = max(nv[0], enc.nv)
            for cl in enc.clauses: so.add_clause(cl + [-a])
        paux = {}
        for p in lab:
            q = fresh(); paux[p] = q
            for l in plits(p, ls): so.add_clause([-q, l])
        sge, tle = {}, {}
        def s_ge(idx, x):
            if x <= (NEG if idx == 0 else 0): return None
            if (idx, x) not in sge:
                a = fresh(); so.add_clause([-a] + [paux[p] for p in lab if lab[p][idx] >= x]); sge[(idx, x)] = a
            return sge[(idx, x)]
        def t_le(idx, y):
            if (idx, y) not in tle:
                a = fresh()
                for p in lab:
                    if lab[p][idx] > y: so.add_clause([-a] + [-l for l in plits(p, lt)])
                if idx == 1 and y < 0: so.add_clause([-a])
                tle[(idx, y)] = a
            return tle[(idx, y)]
        Ovals = sorted({v[0] for v in lab.values()} | {NEG}); Evals = sorted({v[1] for v in lab.values()} | {0})
        found = 0
        for (sidx, tidx) in ((1, 0), (0, 1)):
            for x in (Evals if sidx == 1 else Ovals):
                for y in (Ovals if tidx == 0 else Evals):
                    wmin = max((y - x + c) // 2 + 1, -win.rows)
                    if wmin > win.rows: continue
                    q = fresh(); ass = [acts[wmin], q, t_le(tidx, y)]; a1 = s_ge(sidx, x)
                    if a1: ass.append(a1)
                    for b in range(batch):
                        if not so.solve(assumptions=ass): break
                        m = so.get_model(); e = (pat(m, ls), pat(m, lt), win.gain(m))
                        if e not in edges:
                            edges[e] = (pat(m, lsF), pat(m, ltF)) if STATE else None; out_e[e[0]].append((e[1], e[2])); found += 1
                        so.add_clause([-q] + [-l for l in plits(e[1], lt)])
        so.delete()
        if verbose: print(f"   it {it}: +{found} edges {len(edges)} patterns {len(lab)} [{time.time()-t0:.0f}s]", flush=True)
        if found == 0: return dict(status="VALID", it=it, edges=len(edges), lab=lab)
    return dict(status="UNDECIDED", it=maxit, edges=len(edges), lab=lab)
def window2(): return Window(list(range(6)) + [J, K], list(itertools.combinations([0,1,2,3,4,J,K], 6)), rows=4)
def window3(shapes=True):
    gp = list(itertools.combinations([0,1,2,3,4,5,6,J,K], 6))
    if shapes: gp += [(0,1,6,7,J,K), (0,5,6,7,J,K)]
    return Window(list(range(8)) + [J, K], gp, rows=6)
