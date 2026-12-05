# defect.py -- P139 (2026-12-04, Opus 5.5): SHARPER GLUING, defect chain. For a one-block segment B and a levelled cover (cases: cube + bits at level f),
# bound the arc of B in the family T''(B; D) (= T minus (R) on 5-sets containing a point of D) for EVERY set D of arc points and every arc length at once:
#   per case: normal tables L, W, R and relaxed ones (step model with (R) dropped at its left point j, its right point j+1, or both; end models likewise);
#   Lm = max(L, L_rel - kR), Wm = max(W, W_L - kL, W_R - kR, W_LR - kL - kR), Rm = max(R, R_rel - kL)  (entrywise); each point d of D is charged kR at the step
#   whose RIGHT new point is d (or the left end) and kL at the step whose LEFT new point is d (or the right end): total kL + kR per point of D.
#   (12-04 14:20: first version had kL = 0, which lets the chain relax every left point for free = family T' again.)  Max-plus distributes over max, so L (x) W^(n-1) (x) R over all words <= Lm (x) Wm^(n-1) (x) Rm,
#   hence ARC_{T''} <= bound(Lm, Wm, Rm; n) + (kL + kR) |D|.  The all-lengths check is the same period check as verifyB (target(n) - f).
# Usage: U3=... SLOPE=num/den/const python3 -I defect.py out.json KL,KR case_file ...   (case files: cover3b/cover024 json, any levels)
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chaingen2 as G
out, KS = sys.argv[1], sys.argv[2]; KL, KR = (int(x) for x in KS.split(',')) if ',' in KS else (0, int(KS)); K = KR; U = tuple(int(x) for x in os.environ.get('U3', '0,1,2').split(','))
SN, SD, CONST = (int(x) for x in os.environ.get('SLOPE', '1/1/0').split('/')); PER = max(2 * SD if SN % 2 else SD, 2); INC = SN * PER // SD
SOLVER = os.environ.get('SOLVER', 'cadical195'); V = int(os.environ.get('VLAB', '25')); sh = G.Shape(V, U); N0 = 4 + ((V - len(sh.F)) % 2); t0 = time.time()
def at(S): return tuple(sorted(x % V for x in S))
def endv(p, e, cube, bits, f, drop):
    tp.DROP = set(drop); M = G.Model(sh, (p,), [e], SOLVER, f, f); ca = M.base + M.cube(cube)
    v = [M.maxweight(ca + M.state(bits, p, q)) for q in range(1 << len(bits))]; M.close(); tp.DROP = set(); return v
def stepW(j, cube, bits, f, drop):
    tp.DROP = set(drop); M = G.Model(sh, (j, (j + 1) % V), [j], SOLVER, f, f); n = 1 << len(bits); ca = M.base + M.cube(cube)
    fl = [M.S.solve(assumptions=ca + M.state(bits, j, q)) for q in range(n)]; fr = [M.S.solve(assumptions=ca + M.state(bits, (j + 1) % V, q)) for q in range(n)]
    Wt = [[(M.maxweight(M.cube(cube) + M.state(bits, j, q) + M.state(bits, (j + 1) % V, r)) if fl[q] and fr[r] else G.NEG) for r in range(n)] for q in range(n)]
    M.close(); tp.DROP = set(); return Wt
def emax(*Ms):
    if isinstance(Ms[0][0], list): return [[max(M[i][k] for M in Ms) for k in range(len(Ms[0][0]))] for i in range(len(Ms[0]))]
    return [max(M[i] for M in Ms) for i in range(len(Ms[0]))]
def sub(M, k):
    if isinstance(M[0], list): return [[x - k if G.fin(x) else x for x in row] for row in M]
    return [x - k if G.fin(x) else x for x in M]
def check(T, f):
    for n0 in range(N0, N0 + PER, 2):
        v = T['L']
        for _ in range(n0 - 1): v = G.mp_vm(v, T['W'])
        ok = False
        for kk in range(60):
            n = n0 + PER * kk; bd = G.mp_dot(v, T['R'])
            if bd > (SN * n) // SD + CONST - f: return False, n, bd
            w = v
            for _ in range(PER): w = G.mp_vm(w, T['W'])
            if all((not G.fin(wi)) or (G.fin(vi) and wi <= vi + INC) for wi, vi in zip(w, v)): ok = True; break
            v = w
        if not ok: return False, None, None
    return True, None, None
arc, ed = sh.arc, sh.arc_edges; j = arc[1]; a0, aL = arc[0], arc[-1]
R = {'U': U, 'KL': KL, 'KR': KR, 'solver': SOLVER, 'slope': [SN, SD], 'const': CONST, 'V': V, 'cases': []}; allok = True
for fn in sys.argv[3:]:
    d = json.load(open(fn)); f = d['LEVEL']
    for c in d['cases']:
        cube = [(at(fq), s) for fq, s in c['cube']]; bits = [at(t) for t in c['bits']]
        L0 = endv(a0, ed[0], cube, bits, f, ()); L1 = endv(a0, ed[0], cube, bits, f, (a0,))
        R0 = endv(aL, ed[-1], cube, bits, f, ()); R1 = endv(aL, ed[-1], cube, bits, f, (aL,))
        W0 = stepW(j, cube, bits, f, ()); WL = stepW(j, cube, bits, f, (j,)); WR = stepW(j, cube, bits, f, ((j + 1) % V,)); WLR = stepW(j, cube, bits, f, (j, (j + 1) % V))
        base_ok = check({'L': L0, 'W': W0, 'R': R0}, f)[0]
        T = {'L': emax(L0, sub(L1, KR)), 'W': emax(W0, sub(WL, KL), sub(WR, KR), sub(WLR, KL + KR)), 'R': emax(R0, sub(R1, KL))}
        ok, n, bd = check(T, f); allok &= ok
        R['cases'].append({'file': os.path.basename(fn), 'level': f, 'ok_plain': base_ok, 'ok_defect': ok, 'fail_n': n, 'fail_bound': bd,
                           'relaxed_differs': {'L': L1 != L0, 'R': R1 != R0, 'WL': WL != W0, 'WR': WR != W0, 'WLR': WLR != W0}})
R['all_ok'] = allok; R['ncases'] = len(R['cases']); R['nfail'] = sum(1 for c in R['cases'] if not c['ok_defect']); R['sec'] = round(time.time() - t0, 1)
json.dump(R, open(out, 'w'), indent=1); print(json.dumps({k: v for k, v in R.items() if k != 'cases'}))
for c in R['cases']:
    if not c['ok_defect']: print('FAIL', c)
