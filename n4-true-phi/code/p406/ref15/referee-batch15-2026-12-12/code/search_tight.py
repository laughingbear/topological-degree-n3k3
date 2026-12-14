"""Helper for item 2(c) (OWN): hill-climb planar paths (k = 3, 4) with U > k^2 towards X(h) = k^2 (heights by the exact greedy),
to get positive controls where R1* is tight and U > k^2.  Writes inputs/tight_*.json.  usage: python code/search_tight.py SECONDS SEED"""
import sys, os, random, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib15 import *
T, seed = float(sys.argv[1]), int(sys.argv[2]); rr = random.Random(seed); t0 = time.time(); found = 0
log = logger(os.path.join(ROOT, 'out', 'search_tight_s%d.log' % seed))
log('# command: python code/search_tight.py ' + ' '.join(sys.argv[1:]))
def score(G):
    try: chirotope(G); F = Flip(G)
    except (ValueError, AssertionError): return None
    best = -99; bh = None
    for _ in range(4):
        h = [Fr(rr.randint(-999, 999), 1000) for _ in range(len(G))]
        try: X, h = F.greedy_up(h)
        except ValueError: continue
        if X > best: best, bh = X, h
    return F.U, best, bh
while time.time() - t0 < T:
    k = rr.choice([3, 4]); N = 2 * k + 2
    G = [tuple(Fr(rr.randint(-999, 999), 1000) for _ in range(3)) for _ in range(N)]
    s = score(G)
    if s is None: continue
    for it in range(300):
        if time.time() - t0 > T: break
        G2 = list(G); l = rr.randrange(N); G2[l] = tuple(Fr(rr.randint(-999, 999), 1000) for _ in range(3))
        s2 = score(G2)
        if s2 is None: continue
        val = lambda s: (min(s[1], k * k) + (1 if s[0] > k * k else -3 * (k * k + 1 - s[0])))
        if val(s2) >= val(s): G, s = G2, s2
        if s[0] > k * k and s[1] == k * k:
            found += 1; fn = os.path.join(ROOT, 'inputs', 'tight_k%d_U%d_s%d_%d.json' % (k, s[0], seed, found))
            json.dump(dict(g=[[str(x) for x in g] for g in G], h=[str(x) for x in s[2]], k=k, N=N), open(fn, 'w'))
            log('found k %d U %d X(h) = k^2 = %d -> %s (%.0f s)' % (k, s[0], k * k, os.path.basename(fn), time.time() - t0)); break
log('done: %d found in %.0f s' % (found, time.time() - t0))
