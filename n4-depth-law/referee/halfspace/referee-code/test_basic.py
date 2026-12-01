# Tests: coherence of the orientation / u-independence, Lemma W, Lemma A, A1 (incl. U containing facets), A2 (incl.
# U containing facets and vectors ON the hyperplane), D1, D2.  Exact integer arithmetic throughout.
import sys, json, random, itertools, collections
sys.path.insert(0, '/home/claude/ref')
from td import *
D = sys.argv[1]
rng = random.Random(20261130)
maps = {}
for f in ('maps.json', 'umaps.json', 'conjF_counterexamples.json'):
    for k, v in json.load(open(D + '/' + f)).items():
        if isinstance(v, dict): v = v.get('C', v)
        try:
            maps[f.split('.')[0][:5] + ':' + k] = Map(v)
        except Exception as ex:
            print('could not load', f, k, type(v), ex)
for V in (7, 8, 9, 10, 11, 12, 13): maps[f'cycint{V}'] = Map(cyc_int(V))
for V in (5, 6, 7, 8, 9, 10, 11, 12, 13, 14):
    for t in range(3): maps[f'myrnd{V}_{t}'] = rand_map(V, rng)
print(len(maps), 'maps')
tot = collections.Counter()
for name, m in maps.items():
    V, b = m.V, m.b
    assert m.all_minors_nonzero(), name
    # u-independence of n_k, n0=n4, n1=n3
    nks = set()
    for _ in range(6):
        u, e = m.rand_u(rng); nks.add(tuple(m.nk(e)))
    assert len(nks) == 1, (name, nks)
    nk = nks.pop(); assert nk[0] == nk[4] and nk[1] == nk[3], (name, nk)
    deg = nk[0]
    # link degrees independent of u, all faces
    W = {}
    for T in m.faces:
        if len(T) == 4: W[T] = m.w(T); continue
        vals = {m.w(T, rng) for _ in range(3)}
        assert len(vals) == 1, (name, T, vals)
        W[T] = vals.pop()
    tot['faces with u-independent w_T'] += len(W)
    # Lemma W
    wv = [W[(v,)] for v in range(V)]
    assert max(abs(x) for x in wv) <= b, (name, wv, b); tot['LemmaW ok'] += V
    if max(abs(x) for x in wv) == b: tot['LemmaW tight maps'] += 1
    # Lemma A
    for x in range(V):
        if V - 1 < 5: continue
        d2 = m.delete(x).deg(rng)
        assert abs(deg - d2) <= (V - 4 + 1) // 2, (name, x, deg, d2); tot['LemmaA ok'] += 1
        if abs(deg - d2) == (V - 4 + 1) // 2: tot['LemmaA tight'] += 1
    # A1: random U of all sizes, and U containing whole facets
    Us = []
    for _ in range(30):
        k = rng.randint(1, V); Us.append(tuple(sorted(rng.sample(range(V), k))))
    for _ in range(15):
        G = set(rng.choice(m.F)); extra = rng.sample(range(V), rng.randint(0, 3)); Us.append(tuple(sorted(G | set(extra))))
    Us.append(tuple(range(V)))
    for U in Us:
        S = sum((-1) ** (len(T) - 1) * W[T] for r in (1, 2, 3, 4) for T in itertools.combinations(U, r) if T in m.faces)
        d2 = m.twist(U).deg(rng)
        hasfacet = any(G <= set(U) for G in m.Fsets)
        key = 'A1 ' + ('U contains facet' if hasfacet else 'no facet in U')
        tot[key + (' OK' if S == deg - d2 else ' FAIL')] += 1
        if S != deg - d2: print('A1 FAIL', name, U, S, deg, d2)
    # A2: hyperplanes through 3 vectors (vectors on the hyperplane NOT in U), both sides, all sizes; plus random l
    hyps = [cross4(m.C[a], m.C[b_], m.C[c]) for a, b_, c in itertools.combinations(range(V), 3)]
    if len(hyps) > 120: hyps = rng.sample(hyps, 120)
    hyps += [[rng.randint(-50, 50) for _ in range(4)] for _ in range(60)]
    for l in hyps:
        for sg in (1, -1):
            vals = [sg * dot(l, m.C[x]) for x in range(V)]
            U = tuple(x for x in range(V) if vals[x] > 0)
            S = sum((-1) ** (len(T) - 1) * W[T] for r in (1, 2, 3, 4) for T in itertools.combinations(U, r) if T in m.faces)
            hasfacet = any(G <= set(U) for G in m.Fsets); onplane = sum(v == 0 for v in vals)
            key = 'A2 ' + ('U contains facet' if hasfacet else 'no facet in U') + (' /3 on plane' if onplane else ' /generic l')
            tot[key + (' OK' if S == deg else ' FAIL')] += 1
            if S != deg: print('A2 FAIL', name, U, S, deg)
    # D1/D2
    u, e = m.rand_u(rng); t = m.s * e.prod(1)
    def formula(sig):
        sg = np.array(sig); return int(t[(sg[m.FA] == e).all(1)].sum())
    for _ in range(25):
        sig = [rng.choice((1, -1)) for _ in range(V)]
        Cs = [[sig[i] * int(x) for x in m.C[i]] for i in range(V)]
        d_direct = Map(Cs, big=m.big).deg(rng)
        tot['D1 ' + ('OK' if d_direct == formula(sig) else 'FAIL')] += 1
        assert formula([-x for x in sig]) == formula(sig)
    if V <= 12:
        vals = [formula(sig) for sig in itertools.product((1, -1), repeat=V)]
        Fp = int((m.s > 0).sum()); Fm = int((m.s < 0).sum())
        assert 16 * sum(vals) == (Fp - Fm - 4 * nk[1]) * 2 ** V, name
        tot['D2 mean OK (all 2^V)'] += 1
        # Fourier coefficient of prod_{k in G} sigma_k equals s_G/16, for 5 random facets (full Fourier transform)
        sigs = list(itertools.product((1, -1), repeat=V))
        for fi in rng.sample(range(len(m.F)), 5):
            G = m.F[fi]; coef = sum(v * sg[G[0]] * sg[G[1]] * sg[G[2]] * sg[G[3]] for v, sg in zip(vals, sigs))
            assert 16 * coef == int(m.s[fi]) * 2 ** V, (name, G)
            tot['D2 facet coefficient OK'] += 1
        # degree <= 4 and evenness: a random 5-set and 6-set and odd sets have zero coefficient
        for r in [r_ for r_ in (1, 3, 5, 6) if r_ <= V]:
            A = rng.sample(range(V), r); coef = sum(v * np.prod([sg[a] for a in A]) for v, sg in zip(vals, sigs))
            assert coef == 0, (name, A, coef); tot[f'D2 zero coefficient size {r}'] += 1
    print(name, 'V', V, 'deg', deg, 'nk', nk, 'w_v', wv, flush=True)
print()
for k, v in sorted(tot.items()): print(f'{k}: {v}')
