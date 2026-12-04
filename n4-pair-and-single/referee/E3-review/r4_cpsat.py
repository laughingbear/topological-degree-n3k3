# r4_cpsat.py -- referee check R4: a second engine for R2's numbers.  OR-tools CP-SAT with a linear objective (no cardinality encoding
# of mine anywhere) on the full transfer instance, my encoder (e3ref.py): max S, max FIX, max ARC1, max ARC2, and for every case of the
# parity of t the maximum of its arc under its cube.  Status must be OPTIMAL.  Also a positive control of the conventions: the chirotope
# of random real affine point configurations satisfies every clause of the transfer family.
# Run: python3 -I r4_cpsat.py <dir of e3ref.py> <certificate_branch.json> <out.jsonl> V [V ...]
import sys, json, time, random, itertools
sys.path.insert(0, sys.argv[1])
import e3ref as R
from ortools.sat.python import cp_model

def base(V, t):
    E, sl = R.full_instance(V, t); M = cp_model.CpModel(); x = [None] + [M.NewBoolVar('v%d' % i) for i in range(1, E.n + 1)]
    L = lambda l: x[l] if l > 0 else x[-l].Not()
    for c in E.cl: M.AddBoolOr([L(l) for l in c])
    return E, sl, M, x, L
def optimum(M, expr):
    M2 = M.Clone(); M2.Maximize(expr); S = cp_model.CpSolver(); S.parameters.num_search_workers = 1; S.parameters.max_time_in_seconds = 600
    st = S.Solve(M2)
    if st == cp_model.INFEASIBLE: return None
    assert st == cp_model.OPTIMAL, S.StatusName(st)
    return int(round(S.ObjectiveValue()))
def run(V, t, cert):
    t0 = time.time(); E, sl, M, x, L = base(V, t); sp = R.split(V, t); n, m = t - 4, V - t - 3; lab = R.labels(V, t); par = 'even' if t % 2 == 0 else 'odd'
    tot = lambda key: sum(x[sl[(u, j)][0]] - x[sl[(u, j)][1]] for e in sp[key] for (u, j) in R.slots_on_edge(V, t, e))
    r = {'V': V, 't': t, 'n': n, 'm': m, 'parity': par, 'max_S': optimum(M, tot('FIX') + tot('ARC1') + tot('ARC2')), 'max_FIX': optimum(M, tot('FIX')),
         'max_ARC1': optimum(M, tot('ARC1')), 'max_ARC2': optimum(M, tot('ARC2')), 'bound': R.tgt(n) + R.tgt(m) + 1, 'tgt(n)': R.tgt(n), 'tgt(m)': R.tgt(m)}
    r['cases'] = []
    if (par == 'even' and 6 <= t <= V - 5) or (par == 'odd' and 5 <= t <= V - 4):
        for i, case in enumerate(cert['cases'][par]):
            M2 = M.Clone()
            for f, s in case['cube']: M2.AddBoolAnd([L(s * E.var([lab[a] for a in f]))])
            k = n if case['arc'] == 1 else m; r['cases'].append([i, case['arc'], optimum(M2, tot('ARC%d' % case['arc'])), R.tgt(k) - 1])
        r['ok'] = r['max_S'] <= r['bound'] and r['max_FIX'] <= 2 and r['max_ARC1'] <= R.tgt(n) and r['max_ARC2'] <= R.tgt(m) and all(c[2] is None or c[2] <= c[3] for c in r['cases'])
    r['sec'] = round(time.time() - t0, 1); return r

def real_control(trials=40, seed=7):
    rng = random.Random(seed); bad = 0; tested = 0; svals = []
    def det4(a):
        import fractions
        A = [[fractions.Fraction(v) for v in row] for row in a]; d = fractions.Fraction(1)
        for i in range(4):
            p = next((r for r in range(i, 4) if A[r][i] != 0), None)
            if p is None: return 0
            if p != i: A[i], A[p] = A[p], A[i]; d = -d
            d *= A[i][i]
            for r in range(i + 1, 4):
                f = A[r][i] / A[i][i]
                for c in range(i, 4): A[r][c] -= f * A[i][c]
        return d
    for _ in range(trials):
        V = rng.choice([9, 11, 13]); t = rng.randrange(5, V - 3); pts = [[rng.randint(-10**6, 10**6) for _ in range(3)] + [1] for _ in range(V)]
        chi = {}
        for S4 in itertools.combinations(range(V), 4):
            d = det4([pts[i] for i in S4]); assert d != 0; chi[S4] = 1 if d > 0 else -1
        E, sl = R.full_instance(V, t); val = {i: chi[S4] for S4, i in E.ids.items()}
        for (u, j), (p, m) in sl.items():                                    # slot variables from the definition
            N = R.TWIST(u, t); g, subs = R.facet_and_subs(V, u, j); br = lambda T: R.perm_sign(T) * chi[tuple(sorted(T))] * (-1 if len(set(T) & N) % 2 else 1)
            a = br(g); b = [br(h) for h in subs]; val[p] = 1 if (a == 1 and all(z == -1 for z in b)) else -1; val[m] = 1 if (a == -1 and all(z == 1 for z in b)) else -1
        bad += sum(1 for c in E.cl if not any(val[abs(l)] == (1 if l > 0 else -1) for l in c)); tested += len(E.cl)
        S = sum((val[p] == 1) - (val[m] == 1) for (p, m) in sl.values()); n, m_ = t - 4, V - t - 3; svals.append([V, t, S, R.tgt(n) + R.tgt(m_) + 1])
    return {'real configurations': trials, 'clauses tested': tested, 'violated': bad, 'S exceeds bound': sum(1 for v in svals if v[2] > v[3]), 'max S - bound': max(v[2] - v[3] for v in svals)}

if __name__ == '__main__':
    cert = json.load(open(sys.argv[2])); out = open(sys.argv[3], 'w')
    c = real_control(); print('positive control (real affine configurations):', c, flush=True); out.write(json.dumps({'control': c}) + '\n'); assert c['violated'] == 0
    for V in [int(v) for v in sys.argv[4:]]:
        for t in range(5, V - 3):
            r = run(V, t, cert); out.write(json.dumps(r) + '\n'); out.flush()
            print('V', V, 't', t, '| max S', r['max_S'], 'bound', r['bound'], '| FIX', r['max_FIX'], '| ARC1', r['max_ARC1'], r['tgt(n)'], '| ARC2', r['max_ARC2'], r['tgt(m)'],
                  '| cases (max under cube == tgt-1):', sum(1 for c in r['cases'] if c[2] == c[3]), 'of', len(r['cases']), '| ok', r.get('ok'), '| sec', r['sec'], flush=True)
