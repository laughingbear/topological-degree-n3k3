"""P412 POST-HOC PH5 (prereg note 5, 15:04 PT): Phi_H, the edge rule restricted to crossing pairs.  OWN fast code.
eta on crossing pairs only; for every 6-set T containing >= 4 crossing 4-sets, the crossing pairs in the cyclic order of T's cell cycle
change sign at most twice.  Phi_H = max sum iota eta (MILP core412.solve; witness re-verified with integers).  Valid: Phi_edge <= Phi_H.
usage (cwd math-lab/): python p412/famH412.py TAG MODE ...
  paths file[:idx] ...  | samples json [i0 ...] | thmC kmin kmax | climb N seed wall | climbfrom seed wall json"""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core412 import *
from edgecore import to_fr
TAG, MODE = sys.argv[1], sys.argv[2]; LOGF = open('p412/out/famH412_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p412/famH412.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)   FAMH_TYPES=%s' % os.environ.get('FAMH_TYPES'))
def dep4(G, S):
    a, b, c, d = (G[x] for x in S); return (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c))
def ispos(G, S, cache):
    if S not in cache:
        dp = dep4(G, S); assert all(x != 0 for x in dp); cache[S] = all(x > 0 for x in dp) or all(x < 0 for x in dp)
    return cache[S]
def hstruct(G):
    N = len(G); cache = {}; H = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            S = (i - 1, i, j - 1, j)
            if ispos(G, S, cache): H[S] = -(1 if det3(G[S[1]], G[S[2]], G[S[3]]) > 0 else -1)
    masks = [(sum(1 << x for x in S), S) for S in H]; cells = []; seen = set()
    for (m1, S1), (m2, S2) in itertools.combinations(masks, 2):
        u = m1 | m2; c = bin(u).count('1')
        if c > 6: continue
        base = [x for x in range(N) if u >> x & 1]
        for extra in ([()] if c == 6 else [(x,) for x in range(N) if not u >> x & 1]):
            T = tuple(sorted(base + list(extra)))
            if T in seen: continue
            seen.add(T); mt = sum(1 << x for x in T); inside = [S for m, S in masks if m & mt == m]
            if len(inside) < 4: continue
            subs = [S for S in itertools.combinations(T, 4) if ispos(G, S, cache)]; comp = {S: tuple(sorted(set(T) - set(S))) for S in subs}
            order = [subs[0]]; cur = comp[subs[0]][1]
            while True:
                nx = [S for S in subs if S not in order and cur in comp[S]]
                if not nx: break
                assert len(nx) == 1; order.append(nx[0]); c2 = comp[nx[0]]; cur = c2[0] if c2[1] == cur else c2[1]
            assert len(order) == len(subs) and cur == comp[subs[0]][0], 'not one closed cycle'
            cells.append((T, [S for S in order if S in H]))
    return H, cells
def canon(T, cyc, H):
    """type of the cell (gaps between consecutive labels: 1 or '-') and the cyclic order of its crossing pairs in relative labels, with iota"""
    typ = ''.join('1' if T[t + 1] == T[t] + 1 else '-' for t in range(5)); rel = {x: t for t, x in enumerate(T)}
    seq = [(''.join(str(rel[x]) for x in S)) + ('+' if H[S] == H[cyc[0]] else '-') for S in cyc]; m = len(seq)
    def norm(r):
        return tuple(x[:-1] + ('+' if x[-1] == r[0][-1] else '-') for x in r)
    rots = [norm(tuple(seq[(s + d * t) % m] for t in range(m))) for s in range(m) for d in (1, -1)]; best = min(rots)
    return typ, ' '.join(best)
def phiH(G, want_types=False):
    H, cells = hstruct(G)
    if not H: return 0, H, cells, {}, 0
    keep = os.environ.get('FAMH_TYPES')            # optional: comma list of gap patterns (11-11, 111-1, 1-111, 11111) to keep
    if keep: cells = [(T, c) for T, c in cells if ''.join('1' if T[t + 1] == T[t] + 1 else '-' for t in range(5)) in keep.split(',')]
    cyc = [c for _, c in cells]; val, eta, st = solve(H, cyc, [dict(H)]); ok, vals = verify(cyc, [dict(H)], eta); assert ok and abs(val - vals[0]) < 1e-6
    return vals[0], H, cells, eta, int(st)
types = {}
def run(G, name, extra=''):
    t0 = time.time(); N = len(G); k = (N - 2) // 2; val, H, cells, eta, st = phiH(G)
    for T, cyc in cells:
        key = canon(T, cyc, H); types[key] = types.get(key, 0) + 1
    log('%s: k %d N %d U %d (k^2 %d) | cells with >= 4 crossing pairs: %d | Phi_H %d (status %s) -> Phi_H - k^2 = %+d %s | %.1f s' % (name, k, N, len(H), k * k, len(cells), val, st, val - k * k, extra, time.time() - t0))
    return dict(name=name, k=k, N=N, U=len(H), ncell=len(cells), phi_H=val, st=st)
out = []
if MODE == 'paths':
    for spec in sys.argv[3:]:
        fn, _, idx = spec.partition(':'); d = json.load(open(fn))
        if 'certs' in d: d = d['certs'][int(idx or 0)]
        out.append(run([tuple(to_fr(x) for x in p) for p in d['g']], os.path.basename(spec)))
elif MODE == 'samples':
    S = json.load(open(sys.argv[3])); idx = list(map(int, sys.argv[4:])) or range(len(S))
    for q in idx: out.append(run(frG(S[q]['g']), '%s#%d' % (os.path.basename(sys.argv[3]), q)))
elif MODE == 'thmC':
    for k in range(int(sys.argv[3]), int(sys.argv[4]) + 1): out.append(run(thmC(k), 'ThmC_k%d' % k))
elif MODE in ('climb', 'climbfrom'):
    if MODE == 'climb': N, seed, wall = int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]); S = None
    else: seed, wall = int(sys.argv[3]), float(sys.argv[4]); S = json.load(open(sys.argv[5]))
    rng = np.random.default_rng(seed); t0 = time.time(); best = None; steps = 0; restarts = 0
    def score(Gf):
        try: val, H, cells, eta, st = phiH([tuple(Fr(float(z)) for z in row) for row in Gf])
        except AssertionError: return None
        if st != 0: return None
        k = (len(Gf) - 2) // 2; return (val - k * k, len(H))
    while time.time() - t0 < wall:
        if S is None: Gf = rng.normal(size=(N, 3)); Gf /= np.linalg.norm(Gf, axis=1)[:, None]; q = -1
        else: q = int(rng.integers(len(S))); Gf = np.array([[float.fromhex(z) for z in row] for row in S[q]['g']])
        sc = score(Gf)
        if sc is None: continue
        restarts += 1; stall = 0
        while time.time() - t0 < wall and stall < (150 if S is None else 60):
            G2 = Gf.copy()
            for v in rng.choice(len(Gf), size=rng.integers(1, 3), replace=False): G2[v] += rng.normal(size=3) * rng.choice([0.02, 0.1, 0.4])
            G2 /= np.linalg.norm(G2, axis=1)[:, None]; s2 = score(G2); steps += 1
            if s2 is None: continue
            if s2 >= sc: stall = 0 if s2 > sc else stall + 1; Gf, sc = G2, s2
            else: stall += 1
            if best is None or sc > best:
                best = sc; log('BEST (Phi_H - k^2, U) = %s (start %d) at step %d restart %d (%.0f s)' % (sc, q, steps, restarts, time.time() - t0))
                out.append(dict(score=list(sc), start=q, g=[[float(z).hex() for z in row] for row in Gf])); json.dump(out, open('p412/out/famH412_%s.json' % TAG, 'w'), indent=0)
    log('%s seed %d: %d steps, %d restarts, best (Phi_H - k^2, U) = %s' % (MODE, seed, steps, restarts, best))
if not MODE.startswith('climb'):
    log('SUMMARY %s: %d paths | Phi_H > k^2 on %d %s | max Phi_H - k^2 = %+d | Phi_H == k^2 on %d | not optimal %d' % (TAG, len(out), sum(r['phi_H'] > r['k'] ** 2 for r in out), [r['name'] for r in out if r['phi_H'] > r['k'] ** 2][:10],
        max(r['phi_H'] - r['k'] ** 2 for r in out), sum(r['phi_H'] == r['k'] ** 2 for r in out), sum(r['st'] != 0 for r in out)))
    log('cell types (gap pattern | cyclic order of the crossing pairs, relative labels): count'); [log('   %s | %s : %d' % (k[0], k[1], v)) for k, v in sorted(types.items())]
    json.dump(out, open('p412/out/famH412_%s.json' % TAG, 'w'), indent=0)
