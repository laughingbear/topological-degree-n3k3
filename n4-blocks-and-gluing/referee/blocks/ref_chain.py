# ref_chain.py -- referee's independent chain (attack points 1, 2, 3, 5, 7).
# For every case (cube, bits) of every level f: my own step/end models (ref_core encoder, CryptoMiniSat, my totalizer), tables L, W, R;
# my own max-plus all-lengths check; negative control (target - 1); explicit bounds for n <= NMAX; optional comparison with the
# authors' tables (chaingen2.tables at V = 25, Glucose 4) entry by entry; label independence (my tables at two label sizes).
# Usage: python3 -I ref_chain.py NAME BUNDLE_DIR OUT.json [all|kept KEPT.json] [backend]
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_core as C
name, bundle, out = sys.argv[1:4]; mode = sys.argv[4]; keptf = sys.argv[5] if mode == 'kept' else None
backend = sys.argv[-1] if sys.argv[-1] in ('cms', 'minisat22', 'cadical195', 'glucose4') else 'cms'
CFG = {'B3': dict(U=(0, 1, 2), files=['res_c0_L%d.json' % f for f in (-2, -1, 0, 1, 2)], tgt=lambda n, f: n - f, parity=0, nmin=4),
       'B4': dict(U=(0, 1, 2, 3), files=['b4_c0_L%d.json' % f for f in (-2, -1, 0, 1, 2)], tgt=lambda n, f: (3 * n - 1) // 2 - f, parity=1, nmin=5)}[name]
U = CFG['U']; NINF = None
def at(S, V): return tuple(sorted(x % V for x in S))

def model(V, free, edges, cube, f):
    """F + free points, all T-relations inside, slots of the given edges, cube and FIX = f imposed as hard clauses."""
    I = C.Inst(V, U); F = C.fixed_block(V, U); Fs = set(F); I.relations(F); I.relations(Fs | set(free))
    sl = [I.slot(u, e) for e in edges for u in U if e % V in I.slot_edges(u)]
    fx = [I.slot(u, j) for u in U for j in I.slot_edges(u) if j in Fs and (j + 1) % V in Fs]
    W = C.Weight(I, sl); FX = C.Weight(I, fx)
    a1, a2 = FX.ge(f), FX.le(f); hard = [[I.bvar(at(q, V)) * s] for q, s in cube]
    if a1 is None or a2 is None: hard.append([])           # impossible level
    else: hard += [[l] for l in a1 + a2]
    S = C.Sat([c for c in I.clauses + hard if c] if all(hard) else I.clauses + [[1], [-1]], I.n, backend)
    return I, S, W
def state(I, V, bits, p, q): return [I.bvar(at(list(t) + [p], V)) * (1 if (q >> i) & 1 else -1) for i, t in enumerate(bits)]
def tables(V, cube, bits, f):
    F = C.fixed_block(V, U); Fs = set(F); first = [x for x in F if (x - 1) % V not in Fs][0]; last = (first + len(F) - 1) % V
    arc = [(last + 1 + i) % V for i in range(V - len(F))]; n = 1 << len(bits); j = arc[len(arc) // 2]
    I, S, W = model(V, (arc[0],), [last], cube, f); L = [C.maxweight(S, W, state(I, V, bits, arc[0], q)) for q in range(n)]
    I, S, W = model(V, (arc[-1],), [arc[-1]], cube, f); R = [C.maxweight(S, W, state(I, V, bits, arc[-1], q)) for q in range(n)]
    I, S, W = model(V, (j, j + 1), [j], cube, f)
    fl = [S.solve(state(I, V, bits, j, q)) is not None for q in range(n)]; fr = [S.solve(state(I, V, bits, j + 1, q)) is not None for q in range(n)]
    Wt = [[(C.maxweight(S, W, state(I, V, bits, j, q) + state(I, V, bits, j + 1, r)) if fl[q] and fr[r] else NINF) for r in range(n)] for q in range(n)]
    return {'L': L, 'R': R, 'W': Wt}
# ---- max-plus with None = -infinity ---------------------------------------------------------------------------------
def vm(v, A):
    out = []
    for k in range(len(A[0])):
        c = [v[l] + A[l][k] for l in range(len(v)) if v[l] is not None and A[l][k] is not None]; out.append(max(c) if c else NINF)
    return out
def dot(v, w):
    c = [a + b for a, b in zip(v, w) if a is not None and b is not None]; return max(c) if c else NINF
def dominated(w, v, inc): return all(wi is None or (vi is not None and wi <= vi + inc) for wi, vi in zip(w, v))
def all_lengths(T, f, shift=0, kmax=200):
    """Proves bound(n) <= tgt(n, f) - shift for EVERY n >= nmin with n = parity (mod 2).  v_n = L (x) W^(n-1), bound(n) = v_n . R.
    Certificate: n1 with all admissible n < n1 + p checked explicitly and v_{n+p} <= v_n + c componentwise at n = n1 (then for all later n
    by monotonicity of max-plus products), where tgt(n + p) = tgt(n) + c.  Period p = 2 (B3: c = 2) or p = 4 (B4: c = 6), each residue class separately."""
    tgt = CFG['tgt']; p = 2 if name == 'B3' else 4; c = tgt(100 + p, 0) - tgt(100, 0)
    assert all(tgt(n + p, 0) - tgt(n, 0) == c for n in range(CFG['nmin'], 400))
    res = {'ok': True, 'cert': [], 'tight_n': []}
    for n0 in range(CFG['nmin'], CFG['nmin'] + p, 2):
        v = T['L']
        for _ in range(n0 - 1): v = vm(v, T['W'])
        n = n0; done = False
        for k in range(kmax):
            bd = dot(v, T['R'])
            if bd is not None and bd > tgt(n, f) - shift: return {'ok': False, 'fail_n': n, 'bound': bd, 'target': tgt(n, f) - shift}
            if bd is not None and bd == tgt(n, f) - shift: res['tight_n'].append(n)
            w = v
            for _ in range(p): w = vm(w, T['W'])
            if dominated(w, v, c): res['cert'].append([n0, n]); done = True; break
            v = w; n += p
        if not done: return {'ok': False, 'fail_n': None}
    return res
def explicit(T, f, nmax=120):
    v = T['L']; bad = []; gaps = {}
    for n in range(1, nmax + 1):
        if n > 1: v = vm(v, T['W'])
        if n >= CFG['nmin'] and n % 2 == CFG['parity']:
            bd = dot(v, T['R']); g = None if bd is None else CFG['tgt'](n, f) - bd; gaps[n] = g
            if g is not None and g < 0: bad.append(n)
    return bad, gaps

levels = {}
if mode == 'kept':
    for f, cs in json.load(open(keptf))['kept_cases'].items(): levels[int(f)] = [([(tuple(q), s) for q, s in c['cube']], [tuple(t) for t in c['bits']]) for c in cs]
else:
    for fn in CFG['files']:
        d = json.load(open(os.path.join(bundle, 'cases', fn))); levels[d['LEVEL']] = [([(tuple(q), s) for q, s in c['cube']], [tuple(t) for t in c['bits']]) for c in d['cases']]
compare = os.environ.get('COMPARE', '1') == '1'
if compare:
    sys.path.insert(0, os.path.join(bundle, 'code')); import chaingen2 as G
    def norm(T): return {k: ([[None if x < -10**5 else x for x in r] for r in v] if k == 'W' else [None if x < -10**5 else x for x in v]) for k, v in T.items()}
t0 = time.time(); REC = {'name': name, 'backend': backend, 'mode': mode, 'cases': []}; nall = 0; nok = 0; nneg = 0; neq = 0; nlab = 0; nexp_bad = 0
VA, VB = (25, 41)
for f in sorted(levels):
    for idx, (cube, bits) in enumerate(levels[f]):
        T = tables(VA, cube, [at(t, VA) for t in bits], f)
        r = all_lengths(T, f); neg = all_lengths(T, f, shift=1); bad, gaps = explicit(T, f)
        rec = {'level': f, 'case': idx, 'cube_size': len(cube), 'nbits': len(bits), 'all_lengths_ok': r['ok'], 'cert': r.get('cert'), 'tight_n_first': (r.get('tight_n') or [None])[:3],
               'control_target_minus_1_ok': neg['ok'], 'control_fail_n': neg.get('fail_n'), 'explicit_violations_n<=120': bad,
               'gap_at_min_n': gaps.get(CFG['nmin']), 'min_gap': min([g for g in gaps.values() if g is not None], default=None)}
        if compare:
            sh = G.Shape(VA, U); TA = norm(G.tables(sh, [at(t, VA) for t in bits], cube=[(at(q, VA), s) for q, s in cube], solver='glucose4', fixmin=f, fixmax=f))
            rec['tables_equal_authors'] = (TA == T); neq += rec['tables_equal_authors']
        if len(bits) <= 5:                                            # label independence: my tables again at V = 41 labels
            T2 = tables(VB, cube, [at(t, VB) for t in bits], f); rec['tables_equal_V41'] = (T2 == T); nlab += rec['tables_equal_V41']
        nall += 1; nok += r['ok']; nneg += (not neg['ok']); nexp_bad += bool(bad)
        REC['cases'].append(rec); print(json.dumps(rec), round(time.time() - t0, 1), flush=True)
REC['summary'] = {'cases': nall, 'all_lengths_ok': nok, 'control_fails': nneg, 'tables_equal_authors': neq if compare else None,
                  'label_checked_equal': nlab, 'label_checked': sum(1 for c in REC['cases'] if 'tables_equal_V41' in c), 'explicit_bad': nexp_bad, 'sec': round(time.time() - t0, 1)}
print('SUMMARY', json.dumps(REC['summary'])); json.dump(REC, open(out, 'w'), indent=1)
