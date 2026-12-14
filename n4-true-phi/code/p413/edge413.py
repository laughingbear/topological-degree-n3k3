"""P413 (prereg 2026-12-12 13:02 PT): Phi_edge beyond the violating paths.  usage (cwd work/):
  python p413/edge413.py sweep TAG SHARD NSHARD     Part A: all P407 paths + P408 paths with U <= k^2 (exact Phi_true known)
  python p413/edge413.py walk  TAG K SEED SECONDS START   Part B: hill climb on (Phi_edge, U); START = rand | thmC"""
import sys, os, json, time, math, glob, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from edgecore import *
from fractions import Fraction as Fr
import numpy as np
MODE, TAG = sys.argv[1], sys.argv[2]
LOGF = open('p413/out/edge413_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p413/edge413.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)   EDGE_TLIM=%s' % os.environ.get('EDGE_TLIM', '600'))
def fx(z): return Fr(float.fromhex(z)) if isinstance(z, str) else Fr(float(z))
def evalG(G, tlim=None):
    pos, H, cycles = structure(G); val, st, ub = phi_edge(pos, H, cycles, tlim); return pos, H, cycles, val, st, ub

if MODE == 'sweep':
    sh, nsh = int(sys.argv[3]), int(sys.argv[4]); jobs = []
    for src, ks in (('p407', (4, 5)), ('p408', (4, 5, 6))):
        for k in ks:
            S = json.load(open('%s/out/samples%s_k%d.json' % (src, src[1:], k))); ex = {}
            for f in glob.glob('%s/out/exact407_k%d_sh*.json' % (src, k)):
                for r in json.load(open(f)): ex[r['n']] = r
            for n, s in enumerate(S):
                r0 = ex.get(n)
                if r0 is None or not r0.get('verified'): continue
                if src == 'p408' and r0['U'] > k * k: continue          # already in P410
                jobs.append((src, k, n, s, r0))
    log('Part A: %d paths in total; this shard %d of %d' % (len(jobs), sh, nsh))
    out = []; rng = random.Random(413)
    for t, (src, k, n, s, r0) in enumerate(jobs):
        if t % nsh != sh: continue
        t0 = time.time(); G = [tuple(fx(z) for z in row) for row in s['g']]
        pos, H, cycles, val, st, ub = evalG(G); bad = realised_ok(G, pos, cycles, 200, rng)
        assert len(H) == r0['U'], 'U mismatch %s %d %d: %d vs %d' % (src, k, n, len(H), r0['U'])
        r = dict(src=src, k=k, n=n, cls=s['cls'], U=len(H), npos=len(pos), c1_bad=bad, phi_edge=val, status=int(st), ub=ub, phi_true=r0['phi'])
        out.append(r)
        log('%s k%d #%d cls %s | U %d | Phi_true %d | Phi_edge %s (status %d, ub %s) | k^2 %d | c1 %d | %.0f s'
            % (src, k, n, s['cls'], len(H), r0['phi'], val, st, ('%.2f' % ub) if ub is not None else 'n/a', k * k, bad, time.time() - t0))
    json.dump(out, open('p413/out/edge413_%s.json' % TAG, 'w'), indent=0)

elif MODE == 'walk':
    K, SEED, SECS, START = int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), sys.argv[6]
    N = 2 * K + 2; K2 = K * K; rng = np.random.default_rng(SEED); prng = random.Random(SEED)
    def unit(x): return x / np.linalg.norm(x, axis=-1, keepdims=True)
    def thmC(k):
        V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
        M = C[0]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
        if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
        return unit(C[1:] @ B.T)
    def start():
        return unit(rng.normal(size=(N, 3))) if START == 'rand' else unit(thmC(K) + 0.01 * rng.normal(size=(N, 3)))
    def score(g):
        try: pos, H, cycles, val, st, ub = evalG([tuple(Fr(float(z)) for z in row) for row in g], 60)
        except AssertionError: return None
        if val is None or st != 0: return None
        return (val, len(H)), (pos, H, cycles)
    t0 = time.time(); best = None; recs = []; steps = 0; restarts = 0
    while time.time() - t0 < SECS:
        g = start(); sc = score(g)
        if sc is None: continue
        cur, data = sc; stale = 0; restarts += 1
        while stale < 400 and time.time() - t0 < SECS:
            g2 = g.copy(); i = rng.integers(N); sig = (0.3, 0.1, 0.03)[rng.integers(3)]
            g2[i] = unit(g2[i] + sig * rng.normal(size=3)); s2 = score(g2); steps += 1
            if s2 is None: stale += 1; continue
            if s2[0] > cur: stale = 0
            else: stale += 1
            if s2[0] >= cur: g, cur, data = g2, s2[0], s2[1]
            if best is None or cur > best:
                best = cur; pos, H, cycles = data; bad = realised_ok([tuple(Fr(float(z)) for z in row) for row in g], pos, cycles, 200, prng)
                recs.append(dict(phi_edge=cur[0], U=cur[1], c1_bad=bad, t=round(time.time() - t0), g=[[float(z).hex() for z in row] for row in g]))
                log('record: Phi_edge %d (k^2 %d) U %d | c1 %d | restart %d step %d | %.0f s' % (cur[0], K2, cur[1], bad, restarts, steps, time.time() - t0))
                json.dump(recs, open('p413/out/edge413_%s_records.json' % TAG, 'w'))
    log('END: %d steps, %d restarts, best (Phi_edge, U) = %s, k^2 %d, Phi_edge > k^2 found: %s'
        % (steps, restarts, best, K2, 'YES' if best and best[0] > K2 else 'no'))
