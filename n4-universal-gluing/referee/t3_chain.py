# t3_chain.py -- independent rebuild of the max-plus chain tables (L, W, R) of the kept cases with the referee's encoder (refenc.py),
# in family G, and an independent period check against the target of each theorem. Compared entry by entry with chaingen2.tables at the same V.
#   Step model of edge (j, j+1): points F + {j, j+1}; GP relations (pair meeting U) inside; slots of the fans of U on that edge;
#   FIX = f exactly (slots on edges with both ends in F); cube = unit clauses on fixed 4-sets; state bits at a free point p = chi(t + {p}).
#   L = end model (last fixed point, arc[0]) indexed by the state at arc[0]; R = end model (arc[-1], first fixed point) by the state at arc[-1];
#   W[q][r] = step model with state q at j and r at j+1.  bound(n) = L (x) W^(n-1) (x) R  for an arc of n free points.
# Usage: python3 -I t3_chain.py OUT.json V U "SN/SD/CONST" cover1.json [cover2.json ...] [sample=K]
import sys, os, json, time, random, itertools
sys.path.insert(0, '/home/claude/ref'); import refenc
PK = '/home/claude/ug-pkg/ug-review-2026-12-04/code'; sys.path.insert(0, PK)
os.environ['NOR'] = '1'
import tp, chaingen2 as G
from pysat.solvers import Solver
from pysat.card import ITotalizer
NEG = -10 ** 6
out = sys.argv[1]; V = int(sys.argv[2]); U = tuple(int(x) for x in sys.argv[3].split(',')); SN, SD, CONST = (int(x) for x in sys.argv[4].split('/'))
files = [a for a in sys.argv[5:] if not a.startswith('sample=')]; sample = [int(a[7:]) for a in sys.argv[5:] if a.startswith('sample=')]
PER = 2 * SD if SN % 2 else SD; PER = max(PER, 2); INC = SN * PER // SD
tgt = lambda n, f: (SN * n) // SD + CONST - f
F = sorted(refenc.fixed_block(V, U)); Fs = set(F)
start = [x for x in F if (x - 1) % V not in Fs]; assert len(start) == 1
a0 = start[0]; block = [(a0 + i) % V for i in range(len(F))]; last = block[-1]
arc = [(last + 1 + i) % V for i in range(V - len(F))]; fix_edges = block[:-1]; arc_edges = [last] + arc
at = lambda S: tuple(sorted(x % V for x in S))

class RefModel:
    """window = F + free (0, 1 or 2 free points); slots of the fans on `edges`; FIX = f exactly."""
    def __init__(self, free, edges, f, solver='cadical195'):
        E = self.E = refenc.RefEnc(V); W = Fs | set(free)
        E.window_relations(W, set(U), with_R=False, with_GP=True)
        self.slots = []
        for e in edges:
            assert {e % V, (e + 1) % V} <= W
            for i, u in enumerate(U):
                if e % V in E.fan_slots(u): self.slots.append(E.slot(u, e % V, set(U[:i])))
        # FIX = f : fixed slots (all inside F)
        fs = []
        for e in fix_edges:
            for i, u in enumerate(U):
                if e % V in E.fan_slots(u): fs.append(E.slot(u, e % V, set(U[:i])))
        self.nfix = len(fs)
        neg = [l for (p, m) in fs for l in (-p, m)]; pos = [l for (p, m) in fs for l in (p, -m)]
        base = []; extra = []
        # sum = #p - #m = nfix - #neg_true ; sum >= f <=> #neg_true <= nfix - f ; sum <= f <=> #pos_true (= nfix + sum) <= nfix + f
        t1 = ITotalizer(lits=neg, ubound=len(neg), top_id=E.n); E.n = t1.top_id; extra += t1.cnf.clauses
        k1 = len(fs) - f
        if k1 < 0: v = E.new(); E.cl.append([-v]); base.append(v)
        elif k1 < len(neg): base.append(-t1.rhs[k1])
        t2 = ITotalizer(lits=pos, ubound=len(pos), top_id=E.n); E.n = t2.top_id; extra += t2.cnf.clauses
        k2 = len(fs) + f
        if k2 < 0: v = E.new(); E.cl.append([-v]); base.append(v)
        elif k2 < len(pos): base.append(-t2.rhs[k2])
        self.base = base
        for fo in itertools.combinations(F, 4): E.var(fo)
        for t in itertools.combinations(F, 3):
            for p in free: E.var(list(t) + [p])
        self.lits = [l for (p, m) in self.slots for l in (-p, m)]; self.ns = len(self.slots)
        if self.lits:
            self.tot = ITotalizer(lits=self.lits, ubound=len(self.lits), top_id=E.n); E.n = self.tot.top_id; extra += self.tot.cnf.clauses
        self.S = Solver(name=solver, bootstrap_with=E.cl + extra)
    def cube(self, cube): return [self.E.var(at(fq)) * s for fq, s in cube]
    def state(self, bits, p, q): return [self.E.var(list(at(b)) + [p]) * (1 if (q >> i) & 1 else -1) for i, b in enumerate(bits)]
    def maxweight(self, assume):
        assume = self.base + list(assume)
        if not self.S.solve(assumptions=assume): return NEG
        for w in range(self.ns, -self.ns - 1, -1):
            k = self.ns - w   # #neg_true <= ns - w  <=> sum >= w
            a = [] if k >= len(self.lits) else [-self.tot.rhs[k]]
            if self.S.solve(assumptions=assume + a): return w
        raise RuntimeError
    def close(self): self.S.delete()

def ref_tables(bits, cube, f, solver='cadical195'):
    j = arc[1]
    def endv(p, e):
        M = RefModel((p,), [e], f, solver); ca = M.cube(cube)
        v = [M.maxweight(ca + M.state(bits, p, q)) for q in range(1 << len(bits))]; M.close(); return v
    M = RefModel((j, (j + 1) % V), [j], f, solver); n = 1 << len(bits); ca = M.cube(cube)
    fl = [M.S.solve(assumptions=M.base + ca + M.state(bits, j, q)) for q in range(n)]
    fr = [M.S.solve(assumptions=M.base + ca + M.state(bits, (j + 1) % V, q)) for q in range(n)]
    W = [[(M.maxweight(ca + M.state(bits, j, q) + M.state(bits, (j + 1) % V, r)) if fl[q] and fr[r] else NEG) for r in range(n)] for q in range(n)]
    M.close()
    return {'L': endv(arc[0], arc_edges[0]), 'R': endv(arc[-1], arc_edges[-1]), 'W': W}

fin = lambda a: a > NEG // 2
def mp_vm(v, A): return [max([v[l] + A[l][k] for l in range(len(v)) if fin(v[l]) and fin(A[l][k])] or [NEG]) for k in range(len(A[0]))]
def mp_dot(v, w): return max([a + b for a, b in zip(v, w) if fin(a) and fin(b)] or [NEG])
def period_check(T, f, d=0, kmax=60):
    """bound(n) <= tgt(n, f) - d for every n >= 4 of the parity of m, by explicit check up to the period test."""
    m_par = (V - len(F)) % 2; n0s = [n for n in range(4, 4 + PER) if n % 2 == m_par]
    res = {}
    for n0 in n0s:
        v = T['L']
        for _ in range(n0 - 1): v = mp_vm(v, T['W'])
        ok = None
        for k in range(kmax):
            n = n0 + PER * k; bd = mp_dot(v, T['R'])
            if bd > tgt(n, f) - d: ok = ('FAIL', n, bd, tgt(n, f) - d); break
            w = v
            for _ in range(PER): w = mp_vm(w, T['W'])
            if all((not fin(wi)) or (fin(vi) and wi <= vi + INC) for wi, vi in zip(w, v)): ok = ('OK', n); break
            v = w
        res[n0] = ok if ok else ('NOPERIOD',)
    return res

sh = G.Shape(V, U); t0 = time.time(); results = []; rng = random.Random(2026)
for fn in files:
    d = json.load(open(fn)); f = d['LEVEL']; cases = d['cases']
    idx = list(range(len(cases)))
    if sample: idx = sorted(rng.sample(idx, min(sample[0], len(idx))))
    for ci in idx:
        c = cases[ci]; cube = [(tuple(fq), s) for fq, s in c['cube']]; bits = [tuple(t) for t in c['bits']]
        t1 = time.time()
        Tref = ref_tables(bits, cube, f)
        Tpk = G.tables(sh, [at(t) for t in bits], cube=[(at(fq), s) for fq, s in cube], solver='cadical195', fixmin=f, fixmax=f)
        same = (Tref['L'] == Tpk['L'] and Tref['R'] == Tpk['R'] and Tref['W'] == Tpk['W'])
        pc = period_check(Tref, f); ctrl = period_check(Tref, f, 1)
        r = {'file': os.path.basename(fn), 'level': f, 'case': ci, 'nbits': len(bits), 'cube_size': len(cube), 'tables_equal_chaingen2': same,
             'period_check': pc, 'all_ok': all(v[0] == 'OK' for v in pc.values()), 'control_minus1': ctrl, 'sec': round(time.time() - t1, 1)}
        results.append(r); print(json.dumps(r), flush=True)
summary = {'V': V, 'U': U, 'slope': [SN, SD, CONST], 'ncases': len(results), 'all_tables_equal': all(r['tables_equal_chaingen2'] for r in results),
           'all_chains_ok': all(r['all_ok'] for r in results), 'control_fails': sum(1 for r in results if not all(v[0] == 'OK' for v in r['control_minus1'].values())),
           'sec': round(time.time() - t0, 1), 'results': results}
json.dump(summary, open(out, 'w'), indent=1); print(json.dumps({k: v for k, v in summary.items() if k != 'results'}))
