# t3_tables.py -- referee re-derivation of the defect chain (Task 3).
#  1. Builds the 8 tables of every case (L, L_rel, R, R_rel, W, W_L, W_R, W_LR) with the REFEREE's encoder (ref_enc.py), its own FIX = f constraint,
#     a different solver (default minisat22), a different label size (VREF, default 23) and a different step position (arc[3] instead of arc[1]).
#  2. Builds the same tables with the bundle's code path (defect/tp.py DROP + chaingen2.Model, CaDiCaL, V = 25) and compares them entry by entry.
#  3. Re-does the all-lengths check with the referee's own max-plus code: brute force for every n up to NMAX plus its own period test, for the
#     charges (1,1), (0,0), (1,0), (0,1).
#  4. Saves the referee tables (pickle) for the word-by-word test t3_words.py.
# Usage: U3=0,1,2 SLOPE=1/1/0 python3 t3_tables.py bundle_dir out_prefix case_file ...
import sys, os, json, time, pickle, itertools, importlib.util
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_enc as RE
from pysat.solvers import Solver
from pysat.card import ITotalizer, CardEnc, EncType
bundle, prefix = sys.argv[1], sys.argv[2]
U = tuple(int(x) for x in os.environ.get('U3', '0,1,2').split(',')); SN, SD, CONST = (int(x) for x in os.environ.get('SLOPE', '1/1/0').split('/'))
VREF = int(os.environ.get('VREF', '23')); SOLVER = os.environ.get('RSOLVER', 'minisat22'); NMAX = 200; NEG = float('-inf'); t0 = time.time()
PER = max(2 * SD if SN % 2 else SD, 2); INC = SN * PER // SD
def shape(V):
    F = set()
    for u in U: F |= {(u - 1) % V, u, (u + 1) % V}
    st = [x for x in F if (x - 1) % V not in F]; assert len(st) == 1
    block = [(st[0] + i) % V for i in range(len(F))]; arc = [(block[-1] + 1 + i) % V for i in range(V - len(F))]
    return block, arc
class RModel:
    """referee step/end model: relations inside F and inside F + free (minus (R) meeting `drop`), slots of `edge`, FIX = f"""
    def __init__(self, V, free, edge, f, drop):
        self.V = V; block, arc = shape(V); F = set(block); E = self.E = RE.Ref(V)
        for P in (F, F | set(free)):
            P = sorted(P)
            for Q in itertools.combinations(P, 5):
                if set(Q) & set(U) and not set(Q) & set(drop): E.R(Q)
            for six in itertools.combinations(P, 6):
                for pr in itertools.combinations(six, 2):
                    if set(pr) & set(U): E.GP(six, pr)
        def slots(edges):
            out = []
            for e in edges:
                for i, u in enumerate(U):
                    if e not in RE.slot_edges(V, u): continue
                    lits = [s * E.br(T, U[:i]) for s, T in zip(RE.SLOT_PATTERN, RE.slot_tuples(V, u, e))]
                    p, m = E.new(), E.new()
                    for a in lits: E.hard.append([-p, a]); E.hard.append([-m, -a])
                    E.hard.append([p] + [-a for a in lits]); E.hard.append([m] + lits); out.append((p, m))
            return out
        fs = slots(block[:-1]); self.es = slots([edge]); self.ne = len(self.es)
        for S4 in itertools.combinations(sorted(F), 4): E.x(S4)
        for t in itertools.combinations(sorted(F), 3):
            for p in free: E.x(set(t) | {p})
        cl = list(E.hard); top = E.nv; self.base = []
        flits = [l for p, m in fs for l in (p, -m)]                      # true count = nfs + FIX
        c = len(fs) + f
        if c < 0 or c > len(flits): self.base = None                    # FIX = f impossible by counting
        elif flits:                                                     # FIX = f as HARD clauses, sequential-counter "equals" (not the bundle's two totalizers)
            ce = CardEnc.equals(lits=flits, bound=c, top_id=top, encoding=EncType.seqcounter); top = max(top, ce.nv); cl += ce.clauses
        elits = [l for p, m in self.es for l in (-p, m)]                # true count = ne - weight; a totalizer bounds a count from ABOVE only
        self.et = ITotalizer(lits=elits, ubound=len(elits), top_id=top); cl += self.et.cnf.clauses
        self.S = Solver(name=SOLVER, bootstrap_with=cl)
    def lit(self, S4, s): return self.E.vid[frozenset(S4)] * s
    def maxw(self, assume):
        if self.base is None: return NEG
        a = self.base + assume
        if not self.S.solve(assumptions=a): return NEG
        for w in range(self.ne, -self.ne - 1, -1):
            k = self.ne - w                                             # weight >= w  <=>  count <= ne - w  <=>  not rhs[ne - w]
            if k >= 2 * self.ne or self.S.solve(assumptions=a + [-self.et.rhs[k]]): return w
        raise RuntimeError
def rtables(cube, bits, f):
    V = VREF; block, arc = shape(V); j = arc[3]; j1 = arc[4]; a0, aL = arc[0], arc[-1]; at = lambda S: tuple(sorted(x % V for x in S)); n = 1 << len(bits)
    def st(M, p, q): return [M.lit(set(at(b)) | {p}, 1 if (q >> i) & 1 else -1) for i, b in enumerate(bits)]
    def cu(M): return [M.lit(at(fq), s) for fq, s in cube]
    def endv(p, e, drop):
        M = RModel(V, (p,), e, f, drop); v = [M.maxw(cu(M) + st(M, p, q)) for q in range(n)]; M.S.delete(); return v
    def step(drop):
        M = RModel(V, (j, j1), j, f, drop); W = [[M.maxw(cu(M) + st(M, j, q) + st(M, j1, r)) for r in range(n)] for q in range(n)]; M.S.delete(); return W
    return {'L0': endv(a0, block[-1], ()), 'L1': endv(a0, block[-1], (a0,)), 'R0': endv(aL, aL, ()), 'R1': endv(aL, aL, (aL,)),
            'W0': step(()), 'WL': step((j,)), 'WR': step((j1,)), 'WLR': step((j, j1))}
# ---- bundle path (the code under review), same calls as defect.py
def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(spec); sys.modules[name] = m; spec.loader.exec_module(m); return m
sys.path.insert(0, os.path.join(bundle, 'defect')); import tp as btp, chaingen2 as G
def btables(cube, bits, f, V=25, solver='cadical195'):
    sh = G.Shape(V, U); arc, ed = sh.arc, sh.arc_edges; j = arc[1]; a0, aL = arc[0], arc[-1]; at = lambda S: tuple(sorted(x % V for x in S))
    cube = [(at(fq), s) for fq, s in cube]; bits = [at(t) for t in bits]; n = 1 << len(bits)
    def endv(p, e, drop):
        btp.DROP = set(drop); M = G.Model(sh, (p,), [e], solver, f, f); ca = M.base + M.cube(cube)
        v = [M.maxweight(ca + M.state(bits, p, q)) for q in range(n)]; M.close(); btp.DROP = set(); return v
    def step(drop):
        btp.DROP = set(drop); M = G.Model(sh, (j, (j + 1) % V), [j], solver, f, f); ca = M.base + M.cube(cube)
        fl = [M.S.solve(assumptions=ca + M.state(bits, j, q)) for q in range(n)]; fr = [M.S.solve(assumptions=ca + M.state(bits, (j + 1) % V, q)) for q in range(n)]
        W = [[(M.maxweight(M.cube(cube) + M.state(bits, j, q) + M.state(bits, (j + 1) % V, r)) if fl[q] and fr[r] else G.NEG) for r in range(n)] for q in range(n)]
        M.close(); btp.DROP = set(); return W
    return {'L0': endv(a0, ed[0], ()), 'L1': endv(a0, ed[0], (a0,)), 'R0': endv(aL, ed[-1], ()), 'R1': endv(aL, ed[-1], (aL,)),
            'W0': step(()), 'WL': step((j,)), 'WR': step(((j + 1) % V,)), 'WLR': step((j, (j + 1) % V))}
def norm(T):
    f = lambda x: NEG if x <= G.NEG // 2 else x
    return {k: ([[f(x) for x in row] for row in v] if isinstance(v[0], list) else [f(x) for x in v]) for k, v in T.items()}
# ---- referee max-plus
def vm(v, A): return [max((v[l] + A[l][k] for l in range(len(v))), default=NEG) for k in range(len(A[0]))]
def dot(v, w): return max((a + b for a, b in zip(v, w)), default=NEG)
def emax(*Ms): return [[max(M[i][k] for M in Ms) for k in range(len(Ms[0][0]))] for i in range(len(Ms[0]))] if isinstance(Ms[0][0], list) else [max(M[i] for M in Ms) for i in range(len(Ms[0]))]
def sub(M, k): return [[x - k for x in r] for r in M] if isinstance(M[0], list) else [x - k for x in M]
def charged(T, kL, kR): return emax(T['L0'], sub(T['L1'], kR)), emax(T['W0'], sub(T['WL'], kL), sub(T['WR'], kR), sub(T['WLR'], kL + kR)), emax(T['R0'], sub(T['R1'], kL))
def rcheck(L, W, R, f, m_par):
    """brute force: bound(n) <= target(n) - f for every n <= NMAX of the right parity, n >= 4; plus a period certificate for all larger n"""
    tgt = lambda n: (SN * n) // SD + CONST - f
    vs = {1: L}
    for n in range(2, NMAX + PER + 1): vs[n] = vm(vs[n - 1], W)
    worst = None
    for n in range(4 + m_par, NMAX + 1, 2):
        bd = dot(vs[n], R)
        if bd > tgt(n): return {'ok': False, 'fail_n': n, 'bound': bd, 'target': tgt(n)}
        if bd > NEG and (worst is None or tgt(n) - bd < worst): worst = tgt(n) - bd
    cert = {}
    for n0 in range(4 + m_par, 4 + m_par + PER, 2):                     # one certificate per residue class mod PER
        for n in range(n0, NMAX + 1, PER):
            if all(w == NEG or (v > NEG and w <= v + INC) for w, v in zip(vs[n + PER], vs[n])): cert[n0] = n; break
    return {'ok': len(cert) == len(range(4 + m_par, 4 + m_par + PER, 2)), 'period_from': cert, 'min_slack': worst}
m_par = (25 - len(shape(25)[0])) % 2
res = {'U': U, 'slope': [SN, SD, CONST], 'VREF': VREF, 'rsolver': SOLVER, 'cases': []}; store = []; alleq = True
for fn in sys.argv[3:]:
    d = json.load(open(fn)); f = d['LEVEL']
    for c in d['cases']:
        cube = [(tuple(fq), s) for fq, s in c['cube']]; bits = [tuple(t) for t in c['bits']]
        TR = rtables(cube, bits, f); TB = norm(btables(cube, bits, f)); eq = {k: TR[k] == TB[k] for k in TR}; alleq &= all(eq.values())
        mono = all(a <= b for k0, k1 in (('L0', 'L1'), ('R0', 'R1')) for a, b in zip(TR[k0], TR[k1])) and all(a <= b and b <= c2 for k1 in ('WL', 'WR') for r0, r1, r2 in zip(TR['W0'], TR[k1], TR['WLR']) for a, b, c2 in zip(r0, r1, r2))
        rec = {'file': os.path.basename(fn), 'level': f, 'nbits': len(bits), 'tables_equal_bundle': all(eq.values()), 'monotone': mono, 'checks': {}}
        for kL, kR in ((1, 1), (0, 0), (1, 0), (0, 1)):
            rec['checks'][f'{kL},{kR}'] = rcheck(*charged(TR, kL, kR), f, m_par)
        rec['plain'] = rcheck(TR['L0'], TR['W0'], TR['R0'], f, m_par)
        res['cases'].append(rec); store.append({'file': os.path.basename(fn), 'level': f, 'T': TR})
        print(rec['file'], f, len(bits), 'eq', all(eq.values()), 'mono', mono, {k: v['ok'] for k, v in rec['checks'].items()}, 'plain', rec['plain']['ok'], round(time.time() - t0, 1), flush=True)
res['all_tables_equal_bundle'] = alleq; res['ncases'] = len(res['cases'])
for k in ('1,1', '0,0', '1,0', '0,1'): res['nfail_' + k] = sum(1 for c in res['cases'] if not c['checks'][k]['ok'])
res['nfail_plain'] = sum(1 for c in res['cases'] if not c['plain']['ok']); res['all_monotone'] = all(c['monotone'] for c in res['cases']); res['sec'] = round(time.time() - t0, 1)
json.dump(res, open(prefix + '.json', 'w'), indent=1); pickle.dump(store, open(prefix + '.pkl', 'wb'))
print(json.dumps({k: v for k, v in res.items() if k != 'cases'}))
