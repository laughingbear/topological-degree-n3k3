# Grow configurations at the bound: start from a real configuration with a half-space set U of size h and
# |deg| = f_b(h) at V vertices, insert two new points (not in U) at random places of the cycle and anneal
# (mostly the new points) until |deg| = f_{b+1}(h) at V + 2.  Chains: h=2: 8/10 -> 12 -> 14 -> 16; h=3: 10 -> 12 -> 14; h=4: 12 -> 14.
# Usage: python3 grow.py seconds_per_step seed     (reads/writes out/extremal.json)
import sys, json, time, itertools, os, random
import numpy as np
sys.argv_saved = sys.argv; TL = float(sys.argv[1]); seed = int(sys.argv[2])
sys.argv = ['controls.py', '/home/claude/pkg/review-h3-radon-2026-11-30/code', '0']
import controls
from myref import facets, lift, twist, deg, det4, randu
nrng = np.random.default_rng(seed); rng = random.Random(seed); path = 'out/extremal.json'
def val(P, sg, Fa):
    V = len(P); C = np.hstack([P, np.ones((V, 1))]) * sg; M = C[Fa].transpose(0, 2, 1)
    lam = np.linalg.solve(M, np.broadcast_to(nrng.standard_normal(4), (len(Fa), 4))[..., None])[..., 0]
    return abs(int((np.sign(np.linalg.det(M)) * (lam > 0).all(1)).sum()))
def grow(P0, U0, target, tl):
    V0 = len(P0); V = V0 + 2; Fa = np.array(facets(V)); t0 = time.time(); best = 0; scale = np.abs(P0).max()
    while time.time() - t0 < tl:
        pos = sorted(nrng.choice(V, 2, replace=False).tolist()); old = [k for k in range(V) if k not in pos]
        P = np.zeros((V, 3)); P[old] = P0; P[pos] = scale * nrng.standard_normal((2, 3)); U = tuple(old[u] for u in U0)
        sg = np.ones((V, 1)); sg[list(U)] = -1; s = val(P, sg, Fa); T = 0.3
        for it in range(6000):
            if s >= target or time.time() - t0 > tl: break
            T = max(0.02, T * 0.9993); P2 = P.copy()
            if nrng.random() < 0.8: P2[pos[nrng.integers(2)]] += scale * nrng.choice([1.0, 0.4, 0.15, 0.05]) * nrng.standard_normal(3)
            else: P2[nrng.integers(V)] += scale * nrng.choice([0.1, 0.03]) * nrng.standard_normal(3)
            s2 = val(P2, sg, Fa)
            if s2 >= s or nrng.random() < np.exp((s2 - s) / T): P, s = P2, s2
        best = max(best, s)
        if s >= target:
            Pi = [tuple(int(round(x * 5000 / scale)) for x in p) for p in P]; Li = lift(Pi)
            if all(det4([Li[k] for k in S]) != 0 for S in itertools.combinations(range(V), 4)) and abs(deg(twist(Li, U), randu(rng))) == s: return Pi, U, s
    return None, None, best
ext = json.load(open(path)) if os.path.exists(path) else []
# seeds for h = 3, 4 from the cyclic maps with an inserted vertex (affine form of a half-space set of size h = b)
for V0, h in ((10, 3), (12, 4)):
    if not any(e['V'] == V0 and e['h'] == h for e in ext):
        Cc = controls.cyc(V0 - 1); new = [0.5 * a + 0.5 * b_ + 0.02 * e for a, b_, e in zip(Cc[3], Cc[4], np.random.default_rng(1).standard_normal(4))]
        C = controls.intmap(Cc[:4] + [new] + Cc[4:]); HS = controls.halfspace_sets(C, h); U, ell = HS[0]; L = controls.to_affine(C, U, list(ell))
        b = (V0 - 3) // 2; ext.append({'V': V0, 'h': h, 'U': list(U), 'absdeg': abs(deg(twist(L, U), randu(rng))), 'f': h * b - h * (h - 1) // 2, 'L': [list(v) for v in L], 'src': 'ins'})
# seed for (12, 3): the stored map V12_d9_5cheap (degree 9 = f_4(3) with a half-space triple)
if not any(e['V'] == 12 and e['h'] == 3 and e['absdeg'] == e['f'] for e in ext):
    C = [tuple(int(x) for x in c) for c in json.load(open('/home/claude/pkg/review-h3-radon-2026-11-30/code/maps.json'))['V12_d9_5cheap']]
    for U, ell in controls.halfspace_sets(C, 3):
        L = controls.to_affine(C, U, list(ell)); ext.append({'V': 12, 'h': 3, 'U': list(U), 'absdeg': abs(deg(twist(L, U), randu(rng))), 'f': 9, 'L': [list(v) for v in L], 'src': 'V12_d9_5cheap'})
HSEL = int(os.environ.get('H', '0'))
for h, chain in ((2, (10, 12, 14)), (3, (10, 12)), (4, (12,))):
    if HSEL and h != HSEL: continue
    for V0 in chain:
        seeds = [e for e in ext if e['V'] == V0 and e['h'] == h and e['absdeg'] == e['f']]
        if not seeds: print(f'h={h}: no seed at V={V0}', flush=True); break
        b = (V0 + 2 - 3) // 2; target = h * b - h * (h - 1) // 2; got = 0
        for e in seeds[:2]:
            P0 = np.array(e['P'], float) if 'P' in e else np.array([[v[0] / v[3], v[1] / v[3], v[2] / v[3]] for v in e['L']])
            Pi, U, s = grow(P0, tuple(e['U']), target, TL)
            print(f'h={h}: V={V0} -> {V0+2}: target f={target}: ' + (f'REACHED with U={U}' if Pi else f'best {s}'), flush=True)
            if Pi: ext.append({'V': V0 + 2, 'h': h, 'U': list(U), 'absdeg': s, 'f': target, 'P': Pi, 'src': 'grown'}); got += 1
        json.dump(ext, open(path, 'w'))
json.dump(ext, open(path, 'w'))
