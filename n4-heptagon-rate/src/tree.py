# P496: cube tree over the heptagon signs.  Leaf = cube (partial assignment of the 35 heptagon signs) + integer potential phi on the
# classes of a fixed set FS of state signs, such that EVERY 9-point GP sign map whose heptagon lies in the cube satisfies
#       Q*gain - P + phi(class of J-state) - phi(class of K-state) <= 0.
# Along a real walk the heptagon is constant, so it lies in exactly one leaf; summing gives Q*gain(window) <= P*k + max phi.
# The tree splits a cube on a heptagon sign when the lazy potential search reaches the trigger value.
# This file SEARCHES; the certificate is re-checked independently by verify_leaves.py (fresh CNF, CaDiCaL + drat-trim).
import sys, os, time, json, random, heapq
import numpy as np
from pysat.solvers import Solver
from quot import Col
from col9 import *

P_NUM, Q_DEN = int(os.environ.get('P496_P', 3)), int(os.environ.get('P496_Q', 2))
FS10 = [(0,1,2),(0,2,3),(0,3,4),(0,4,5),(0,5,6),(0,1,6),(1,2,3),(2,3,4),(3,4,5),(4,5,6)]

# fallback list of state-sign sets: a cube that FAILS (H-consistent walk beyond potential 40) is retried one level up
FSLIST = [FS10, FS10 + [(0,2,5)], FS10 + [(0,2,5),(0,2,4),(0,3,5)], FS10 + [(0,2,5),(0,2,4),(0,3,5),(0,1,3),(0,1,4),(0,1,5),(0,2,6),(0,3,6),(0,4,6)]]

FSLIST.append(FSLIST[3] + [T for T in __import__('itertools').combinations(range(7), 3) if T not in FSLIST[3]])   # level 4: all 35 signs = exact chain

class Engine:
    def __init__(self, FS):
        self.FS = [tuple(x) for x in FS]; self.ns = len(FS)
        self.jl = [VAR[T + (7,)] for T in self.FS]; self.kl = [VAR[T + (8,)] for T in self.FS]
        self.fresh()
    def fresh(self):
        self.col = Col(); self.s = self.col.s; self.top = self.col.top; self.n = {}; self.nleaf = 0; self.ncalls = 0
    def new(self):
        self.top += 1; return self.top
    def cls(self, sg, ls):
        c = 0
        for i, v in enumerate(ls):
            if sg[v] > 0: c |= 1 << i
        return c
    def jlits(self, c): return [v if c >> i & 1 else -v for i, v in enumerate(self.jl)]
    def nvar(self, c):
        if c not in self.n:
            nn = self.new(); self.n[c] = nn
            self.s.add_clause([-(v if c >> i & 1 else -v) for i, v in enumerate(self.kl)] + [nn])   # (K-class = c) -> n_c
        return self.n[c]
    def leaf(self, cube, trig, cap_classes=10**6):
        """lazy potential for the cube. Returns ('POT', phi) or ('WALK', (classes, gains, witnesses))"""
        self.nleaf += 1
        phi = {}; B = {}; node = {}; stack = []; vmax = 0
        def getB(u):
            if u not in B:
                B[u] = self.new()
                for c, v in phi.items():
                    if v > u: self.s.add_clause([-B[u], -self.nvar(c)])
            return B[u]
        def raise_phi(c, val):
            nonlocal vmax
            old = phi.get(c, 0)
            if val <= old: return False
            for u in B:
                if old <= u < val: self.s.add_clause([-B[u], -self.nvar(c)])
            phi[c] = val; vmax = max(vmax, val); return True
        def ask(assum, t, u):
            a = list(cube) + [self.col.sel[t]] + assum
            if u < vmax: a.append(getB(u))
            self.ncalls += 1
            if not self.s.solve(assumptions=a): return None
            mdl = self.s.get_model(); sg = {x: (1 if mdl[x - 1] > 0 else -1) for x in range(1, NX + 1)}
            return sg
        def record(sg):
            g = gain_of(sg); cu = self.cls(sg, self.jl); cv = self.cls(sg, self.kl)
            val = phi.get(cu, 0) + Q_DEN * g - P_NUM
            assert val > phi.get(cv, 0)
            raise_phi(cv, val)
            nu = node.get(cu) or (None, cu, None, None); node[cv] = (nu, cv, g, sg)
            if val >= trig:
                w = []; gs = []; ws = []; x = node[cv]
                while x is not None: w.append(x[1]); gs.append(x[2]); ws.append(x[3]); x = x[0]
                w.reverse(); gs.reverse(); ws.reverse(); return (w, gs[1:], ws[1:])
            heapq.heappush(stack, (-val, cv)); return None
        D = {}
        def getD(v):
            if v not in D:
                d = self.new(); ys = []
                for t in range(3, -4, -1):
                    u = v + Q_DEN * t - P_NUM - 1
                    if u < 0: continue
                    y = self.new(); ys.append(y); self.s.add_clause([-y, self.col.sel[t]]); self.s.add_clause([-y, getB(u)])
                self.s.add_clause([-d] + ys); D[v] = d
            return D[v]
        def ask1(assum, v):
            self.ncalls += 1
            if not self.s.solve(assumptions=list(cube) + assum + [getD(v)]): return None
            mdl = self.s.get_model(); return {x: (1 if mdl[x - 1] > 0 else -1) for x in range(1, NX + 1)}
        while True:
            while stack:
                negv, c = heapq.heappop(stack)
                if -negv != phi.get(c, 0): continue      # stale entry
                jl = self.jlits(c)
                while True:
                    sg = ask1(jl, phi.get(c, 0))
                    if sg is None: break
                    r = record(sg)
                    if r: return 'WALK', r
            sg = ask1([], 0)
            if sg is None: return 'POT', phi
            r = record(sg)
            if r: return 'WALK', r
    def recheck(self, cube, walk):
        """is the parent's refuting walk still realisable edge by edge inside this cube? returns it with fresh witnesses, or None"""
        w, gs, ws = walk; nws = []
        for i in range(len(gs)):
            a = list(cube) + self.jlits(w[i]) + [(v if w[i + 1] >> j & 1 else -v) for j, v in enumerate(self.kl)] + [self.col.sel[gs[i]]]
            self.ncalls += 1
            if not self.s.solve(assumptions=a): return None
            mdl = self.s.get_model(); nws.append({x: (1 if mdl[x - 1] > 0 else -1) for x in range(1, NX + 1)})
        return (w, gs, nws)
    def split_var(self, cube, walk):
        """choose a free heptagon sign to split on: fix H* = heptagon of the first witness, find edges of the walk that are not
        realisable with H*, take a free sign from the UNSAT cores. None if every edge is realisable with H* (H-consistent walk)."""
        w, gs, ws = walk; fixed = {abs(l) for l in cube}
        cnt = {}
        for ref in (ws[0], ws[-1]):
            hstar = [v if ref[v] > 0 else -v for v in HV]
            for i in range(len(gs)):
                a = hstar + self.jlits(w[i]) + [(v if w[i + 1] >> j & 1 else -v) for j, v in enumerate(self.kl)] + [self.col.sel[gs[i]]]
                self.ncalls += 1
                if self.s.solve(assumptions=a): continue
                core = [abs(l) for l in self.s.get_core() if abs(l) in HV and abs(l) not in fixed]
                for v in core: cnt[v] = cnt.get(v, 0) + 1.0 / len(core)
            if cnt: break
        if not cnt: return None
        return max(cnt, key=lambda v: (cnt[v], -v))

def run(FS, trig, tmax, out, Hbin=None, root=(), maxdepth=35, order='dfs'):
    engs = {0: Engine(FSLIST[0])}; T0 = time.time(); nesc = 0
    Hs = np.fromfile(Hbin, dtype=np.uint64) if Hbin else None
    def count(cube):
        if Hs is None: return 0
        m = 0; val = 0
        for l in cube:
            j = HV.index(abs(l)); m |= 1 << j
            if l > 0: val |= 1 << j
        return int(((Hs & np.uint64(m)) == np.uint64(val)).sum())
    tot = count(list(root)); done = 0; nleaves = 0; nsplit = 0; maxphi = 0; fails = []
    stack = [(list(root), trig, None, int(os.environ.get("P496_LV0", 0)))]; last = T0; depth_hist = {}; ninh = 0
    if os.path.exists(out + '.open'):
        stack = [((e, trig, None, 0) if (not e or isinstance(e[0], int)) else (e[0], trig, None, e[1])) for e in json.load(open(out + '.open'))]; f = open(out, 'a'); print("resumed with", len(stack), "open cubes", flush=True)
    else:
        f = open(out, 'w'); f.write(json.dumps({'P': P_NUM, 'Q': Q_DEN, 'FS': FSLIST[0], 'FSLIST': FSLIST, 'root': list(root)}) + '\n')
    while stack:
        if time.time() - T0 > tmax: break
        cube, tg, pw, lv = stack.pop()
        if lv not in engs: engs[lv] = Engine(FSLIST[lv])
        eng = engs[lv]
        if eng.nleaf > 25: eng.fresh()
        r = eng.recheck(cube, pw) if (pw is not None and tg == trig) else None
        if r is not None: st = 'WALK'; eng.nleaf += 0.2; ninh += 1
        else: st, r = eng.leaf(cube, tg)
        if st == 'POT':
            nleaves += 1; c = count(cube); done += c; mp = max(r.values()) if r else 0; maxphi = max(maxphi, mp)
            depth_hist[len(cube)] = depth_hist.get(len(cube), 0) + 1
            f.write(json.dumps({'cube': cube, 'phi': sorted(r.items()), 'nH': c, 'fs': lv}) + '\n')
        else:
            v = eng.split_var(cube, r)
            if v is None:
                if tg < int(os.environ.get("P496_ESC", 12)): stack.append((cube, tg * 2, None, lv)); continue
                if lv + 1 < len(FSLIST): stack.append((cube, trig, None, lv + 1)); nesc += 1; continue
                fails.append(cube); f.write(json.dumps({'FAIL': cube, 'gains': r[1]}) + '\n'); print("FAIL (H-consistent walk beyond cap)", cube, r[1], flush=True); continue
            nsplit += 1
            stack.append((cube + [-v], trig, r, lv)); stack.append((cube + [v], trig, r, lv))
        if time.time() - last > 30:
            last = time.time()
            print(f"  t={last-T0:.0f}s leaves {nleaves} splits {nsplit} open {len(stack)} covered {done}/{tot} = {done/max(tot,1):.4%} maxphi {maxphi} inherited-fails {ninh} escalations {nesc}", flush=True)
            f.flush(); json.dump([(c, lv) for c, tg, pw, lv in stack], open(out + '.open.tmp', 'w')); os.replace(out + '.open.tmp', out + '.open.snap')
    f.close(); json.dump([(c, lv) for c, tg, pw, lv in stack], open(out + '.open', 'w'))
    print(f"END t={time.time()-T0:.0f}s leaves {nleaves} splits {nsplit} open {len(stack)} covered {done}/{tot} = {done/max(tot,1):.4%} maxphi {maxphi} fails {len(fails)} escalations {nesc} depth hist {sorted(depth_hist.items())}", flush=True)
    return len(stack) == 0 and not fails

if __name__ == '__main__':
    out = sys.argv[1]; trig = int(sys.argv[2]); tmax = float(sys.argv[3]); Hbin = sys.argv[4] if len(sys.argv) > 4 and sys.argv[4] != '-' else None
    root = [int(x) for x in os.environ.get('P496_ROOT', '').split(',') if x]
    ok = run(FS10, trig, tmax, out, Hbin, root)
    print("COMPLETE" if ok else "INCOMPLETE")
