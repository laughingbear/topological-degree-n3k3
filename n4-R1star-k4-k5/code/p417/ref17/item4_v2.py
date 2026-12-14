"""Item 4 (OWN): (V2) and (AV2).
D2(gamma) = max over edge-rule eta (all positive 4-sets, all cells) of min_l D2_l(eta), D2_l = X(gamma) - X(gamma minus g_l, g_l+1);
(V2) says D2 <= n - 2 (n = number of arcs).  Own MILP (descent formulation), witness rechecked with integers.
modes:
  sample RUN LOG        Theorem C k = 2..5 and all prefixes N >= 5; P408 k = 4 #0..#19 (compared with P412's del412_p408k4.json);
                        50 own random Gaussian paths at N = 8, 9, 10; (AV2): P412's stored Theorem C k = 5 witness rechecked, and
                        own MILP for max_eta sum_l D2_l at Theorem C k = 5.
  hunt RUN LOG N seed seconds [start]   hill climb on the path maximising (D2 - (n-2), -number of l attaining the min, U) from random / sample / witness starts.
"""
import sys, os, json, time, random, math, itertools, ast
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
from milp17 import max_min_linear
import numpy as np
from scipy.optimize import linprog
MODE, RUN, LOGP = sys.argv[1], sys.argv[2], sys.argv[3]
out = open(LOGP, 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()

def forms(chi, which, H=None):
    N = chi.N; full = list(range(N))
    if H is None: H, _ = crossing(chi)
    Fs = []
    for l in range(N - which + 1):
        vs = full[:l] + full[l + which:]
        Hm, _ = crossing(chi, vs); D = dict(H)
        for S, io in Hm.items(): D[S] = D.get(S, 0) - io
        Fs.append({S: v for S, v in D.items() if v != 0})
    return Fs

def D2_of(G, tlim=120):
    chi = Chi.from_G(G); pos = chi.positive(); cells = list(all_cells(chi).values()); H, _ = crossing(chi)
    F2 = forms(chi, 2, H)
    if not pos: return 0, [0] * len(F2), len(H), 0
    v, eta, st, db = max_min_linear(sorted(pos), cells, F2, tlim=tlim)
    assert all(changes([eta[S] for S in c]) <= 2 for c in cells)
    vals = [sum(c * eta[S] for S, c in D.items()) for D in F2]
    assert abs(v - min(vals)) < 1e-6
    return min(vals), vals, len(H), st

def lp_bound(G):
    """LP relaxation of the D2 max-min (upper bound, continuous) - used only as a tie-break score in the climb"""
    chi = Chi.from_G(G); pos = sorted(chi.positive()); cells = [c for c in all_cells(chi).values() if len(c) >= 4]
    if not pos: return 0.0
    H, _ = crossing(chi); F2 = forms(chi, 2, H); ix = {S: q for q, S in enumerate(pos)}; nS = len(pos)
    nd = sum(len(c) for c in cells); nv = nS + nd + 1
    Aub = []; bub = []
    off = nS
    for c in cells:
        m = len(c)
        for t in range(m):
            r = np.zeros(nv); r[ix[c[t]]] = 1; r[ix[c[(t + 1) % m]]] = -1; r[off + t] = -1; Aub.append(r); bub.append(0)
        r = np.zeros(nv); r[off:off + m] = 1; Aub.append(r); bub.append(1); off += m
    for D in F2:
        r = np.zeros(nv); r[-1] = 1
        for S, v in D.items(): r[ix[S]] = -2 * v
        Aub.append(r); bub.append(-sum(D.values()))
    cobj = np.zeros(nv); cobj[-1] = -1
    res = linprog(cobj, A_ub=np.array(Aub), b_ub=np.array(bub), bounds=[(0, 1)] * (nv - 1) + [(-1e4, 1e4)], method='highs')
    return -res.fun

if MODE == 'sample':
    # Theorem C and prefixes
    for k in range(2, 6):
        G = thmC_G(k)
        for Np in range(5, len(G) + 1):
            d2, vals, U, st = D2_of(G[:Np]); n = Np - 1
            P('thmC k %d prefix N %2d: U %2d D2 %d (n-2 = %d) all %s %s' % (k, Np, U, d2, n - 2, vals, 'VIOLATION' if d2 > n - 2 else ''))
    # P408 k = 4 #0..19 vs P412
    ref = json.load(open(os.path.join(RUN, 'p412/out/del412_p408k4.json')))
    paths = load_list(os.path.join(RUN, 'p408/out/samples408_k4.json')); agree = 0
    for q in range(20):
        d2, vals, U, st = D2_of(parse_g(paths[q]['g'])); r = int(ref[q]['D2']); agree += (r == d2)
        P('P408 k4 #%d: U %d D2 %d (budget 7) P412 %d %s' % (q, U, d2, r, '' if r == d2 else 'MISMATCH'))
    P('P408 k4 #0-19: own D2 equals P412 on %d of 20' % agree)
    rng = random.Random(41717); worst = {}
    for N in (8, 9, 10):
        for t in range(50 if N == 10 else 50):
            G = random_G(N, rng); d2, vals, U, st = D2_of(G); n = N - 1
            worst[N] = max(worst.get(N, -99), d2 - (n - 2))
            if d2 > n - 2: P('VIOLATION random N %d: %s' % (N, [[str(x) for x in r] for r in G]))
        P('random N %d (50 paths): max D2 - (n-2) = %d' % (N, worst[N]))
    # (AV2): stored witness and own MILP at Theorem C k = 5
    G = thmC_G(5); chi = Chi.from_G(G); pos = chi.positive(); cells = list(all_cells(chi).values()); H, _ = crossing(chi)
    F2 = forms(chi, 2, H); n = len(G) - 1
    Ssum = {}
    for D in F2:
        for S, v in D.items(): Ssum[S] = Ssum.get(S, 0) + v
    v, eta, st, db = max_min_linear(sorted(pos), cells, [], objective=Ssum, tlim=600)
    ok = all(changes([eta[S] for S in c]) <= 2 for c in cells); vals = [sum(c * eta[S] for S, c in D.items()) for D in F2]
    P('(AV2) Theorem C k = 5 (own construction): own MILP max_eta sum_l D2_l = %s (status %d, dual bound %s); witness: edge rule %s, D2_l %s, sum %d, X %d; n(n-2) = %d, n(n-1)-1 = %d'
      % (round(v), st, db, ok, vals, sum(vals), sum(H[S] * eta[S] for S in H), n * (n - 2), n * (n - 1) - 1))
    sys.exit(0)

if MODE == 'hunt':
    N = int(sys.argv[4]); seed = int(sys.argv[5]); wall = float(sys.argv[6]); start = sys.argv[7] if len(sys.argv) > 7 else 'random'
    rng = random.Random(seed); n = N - 1; t0 = time.time(); steps = 0; best_overall = None
    starts = []
    if start == 'samples':
        for src in ('p408', 'p407'):
            for d in load_list(os.path.join(RUN, '%s/out/samples%s_k4.json' % (src, src[1:]))):
                if len(d['g']) == N: starts.append(parse_g(d['g']))
        rng.shuffle(starts)
    elif start == 'witness':
        for f, idx in (('p412/out/del412_climb_N9_s4122.json', 11), ('p412/out/del412_climbfromD2_p408_s4142.json', -1)):
            d = json.load(open(os.path.join(RUN, f)))[idx]; g = parse_g(d['g'])
            if len(g) == N: starts.append(g)
    elif start == 'thmC':
        k = (N - 2) // 2; starts.append(thmC_G(k)[:N])
    P('# hunt N %d seed %d wall %.0f s start %s' % (N, seed, wall, start))
    restart = 0
    while time.time() - t0 < wall:
        if starts:
            G = []
            for r in starts[restart % len(starts)]:
                v = np.array([float(x) for x in r]); v = v + (0.05 * (restart // len(starts) > 0)) * np.array([rng.gauss(0, 1) for _ in range(3)])
                v /= np.linalg.norm(v); G.append(tuple(Fr(int(x * 2 ** 30), 2 ** 30) for x in v))
        else: G = random_G(N, rng)
        restart += 1
        def score(G):
            try:
                d2, vals, U, st = D2_of(G, tlim=60)
            except (ValueError, AssertionError):
                return None
            m = min(vals)
            return (d2 - (n - 2), -sum(1 for x in vals if x == m), U), vals, U
        sc = score(G)
        if sc is None: continue
        cur, vals, U = sc; sigma = 0.25; stale = 0
        while time.time() - t0 < wall and stale < 400:
            G2 = list(G); i = rng.randrange(N)
            sigma = rng.choice([0.03, 0.1, 0.3])
            v = np.array([float(x) for x in G2[i]]) + sigma * np.array([rng.gauss(0, 1) for _ in range(3)])
            v /= np.linalg.norm(v); G2[i] = tuple(Fr(int(x * 2 ** 30), 2 ** 30) for x in v)
            sc2 = score(G2); steps += 1
            if sc2 is None: continue
            if sc2[0] >= cur:
                if sc2[0] > cur: stale = 0
                else: stale += 1
                G, cur, vals, U = G2, sc2[0], sc2[1], sc2[2]
            else:
                stale += 1
            if cur[0] > 0:
                P('!!! (V2) VIOLATION candidate N %d: D2 - (n-2) = %d, D2_l %s; g = %s' % (N, cur[0], vals, [[str(x) for x in r] for r in G]))
                d2, vals2, U2, st = D2_of(G, tlim=600)
                P('    recheck with tlim 600: D2 %d status %d' % (d2, st))
                break
        if best_overall is None or cur > best_overall[0]: best_overall = (cur, U, [[str(x) for x in r] for r in G], vals)
        P('restart %d: end score %s (D2 - (n-2), -#l at the min, U), U %d, D2_l %s, total steps %d, %.0f s' % (restart, cur, U, vals, steps, time.time() - t0))
    P('# done: %d evaluations, best %s (U %d, D2_l %s)' % (steps, best_overall[0], best_overall[1], best_overall[3]))
    json.dump(dict(best=best_overall), open(LOGP.replace('.log', '.json'), 'w'))
