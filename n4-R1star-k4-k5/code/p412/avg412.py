"""P412 POST-HOC PH3 (prereg note 3, 14:46 PT): averaged deletion statements.  S2(eta) = sum over l = 0..n-1 of D2_l(eta) (adjacent pair
l, l+1 deleted), S1(eta) = sum over l = 0..n of D1_l(eta); both linear in eta.  S2max / S1max = max over edge-rule eta (MILP, float);
the witness is re-verified with integers (core412.verify).   (AV2): S2max <= n(n-2).   (AV2w): S2max <= n(n-1) - 1.
usage (cwd math-lab/): python p412/avg412.py TAG thmCfull kmin kmax (full length only) | TAG json      json = list of dicts with 'g' (hex floats);  or  TAG thmC kmin kmax"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core412 import *
TAG = sys.argv[1]; LOGF = open('p412/out/avg412_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p412/avg412.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
def add(*Ds):
    c = {}
    for D in Ds:
        for S, v in D.items(): c[S] = c.get(S, 0) + v
    return {S: v for S, v in c.items() if v != 0}
def one(G, name):
    t0 = time.time(); N = len(G); n = N - 1; pos, H, cycles = structure(G); full = list(range(N))
    if not pos: return dict(name=name, N=N, U=0, S2=0, S1=0, st=0)
    D1s = [lin(H, Hof(G, full[:l] + full[l + 1:], pos)) for l in range(N)]; D2s = [lin(H, Hof(G, full[:l] + full[l + 2:], pos)) for l in range(N - 1)]
    out = dict(name=name, N=N, U=len(H)); sts = []
    for key, Ds in (('S2', D2s), ('S1', D1s)):
        val, eta, st = solve(pos, cycles, [add(*Ds)]); ok, vals = verify(cycles, Ds, eta); assert ok and abs(val - sum(vals)) < 1e-6
        out[key] = sum(vals); out[key + '_all'] = vals; sts.append(int(st)); out[key + '_X'] = sum(io * eta[S] for S, io in H.items())
    out['st'] = max(sts)
    log('%s: N %d n %d U %d | S2max %d vs n(n-2) = %d, n(n-1)-1 = %d  (D2 %s, X %d) | S1max %d (D1 %s, X %d) | status %s | %.1f s'
        % (name, N, n, len(H), out['S2'], n * (n - 2), n * (n - 1) - 1, out['S2_all'], out['S2_X'], out['S1'], out['S1_all'], out['S1_X'], sts, time.time() - t0))
    return out
out = []
if sys.argv[2] == 'climbfrom':      # TAG climbfrom seed wall json [i0 ...]: hill climb on S2max - (n(n-1) - 1), small moves, starts from the given paths
    seed, wall = int(sys.argv[3]), float(sys.argv[4]); rng = np.random.default_rng(seed); S = json.load(open(sys.argv[5])); idx = list(map(int, sys.argv[6:])) or list(range(len(S))); t0 = time.time()
    _log = log; quiet = [True]
    def log(*a):
        if not quiet[0]: _log(*a)
    def score(Gf):
        try: r = one([tuple(Fr(float(z)) for z in row) for row in Gf], 'climb')
        except AssertionError: return None, None
        if 'S2_all' not in r or r['st'] != 0: return None, None
        n = len(Gf) - 1; return (r['S2'] - (n * (n - 1) - 1), r['U']), r
    best = None; steps = 0; restarts = 0
    while time.time() - t0 < wall:
        q = int(rng.choice(idx)); Gf = np.array([[float.fromhex(z) for z in row] for row in S[q]['g']]); N = len(Gf); sc, r = score(Gf)
        if sc is None: continue
        restarts += 1; stall = 0
        while time.time() - t0 < wall and stall < 40:
            G2 = Gf.copy()
            for v in rng.choice(N, size=rng.integers(1, 3), replace=False): G2[v] += rng.normal(size=3) * rng.choice([0.01, 0.05, 0.2])
            G2 /= np.linalg.norm(G2, axis=1)[:, None]; s2, r2 = score(G2); steps += 1
            if s2 is None: continue
            if s2 >= sc: stall = 0 if s2 > sc else stall + 1; Gf, sc, r = G2, s2, r2
            else: stall += 1
            if best is None or sc > best:
                best = sc; _log('BEST (S2max - (n(n-1)-1), U) = %s from start #%d at step %d restart %d (%.0f s); D2 = %s' % (sc, q, steps, restarts, time.time() - t0, r['S2_all']))
                rr = dict(r); rr['g'] = [[float(z).hex() for z in row] for row in Gf]; rr['start'] = q; out.append(rr); json.dump(out, open('p412/out/avg412_%s.json' % TAG, 'w'), indent=0)
    _log('climbfrom S2 seed %d: %d steps, %d restarts, best (S2max - (n(n-1)-1), U) = %s' % (seed, steps, restarts, best)); sys.exit(0)
if sys.argv[2] == 'thmCfull':
    for k in range(int(sys.argv[3]), int(sys.argv[4]) + 1): out.append(one(thmC(k), 'ThmC_k%d' % k))
elif sys.argv[2] == 'thmC':
    for k in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
        G = thmC(k)
        for N in range(5, len(G) + 1): out.append(one(G[:N], 'ThmC_k%d_prefix%d' % (k, N)))
else:
    S = json.load(open(sys.argv[2]))
    for q, d in enumerate(S):
        if 'g' in d: out.append(one(frG(d['g']), '%s#%d' % (os.path.basename(sys.argv[2]), q)))
n_ = lambda r: r['N'] - 1
log('SUMMARY %s: %d paths | (AV2) S2max > n(n-2) on %d %s | (AV2w) S2max > n(n-1)-1 on %d | max S2max - n(n-2) = %s | S2max == n(n-2) on %d | not optimal %d'
    % (TAG, len(out), sum(r['S2'] > n_(r) * (n_(r) - 2) for r in out), [r['name'] for r in out if r['S2'] > n_(r) * (n_(r) - 2)][:10], sum(r['S2'] > n_(r) * (n_(r) - 1) - 1 for r in out),
       max(r['S2'] - n_(r) * (n_(r) - 2) for r in out), sum(r['S2'] == n_(r) * (n_(r) - 2) for r in out), sum(r['st'] != 0 for r in out)))
json.dump(out, open('p412/out/avg412_%s.json' % TAG, 'w'), indent=0)
