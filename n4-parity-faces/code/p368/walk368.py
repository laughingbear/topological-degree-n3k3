"""P368: fresh full-path evidence for the conflict-lemma proof (the P367 walk states lived in a kernel workdir that no longer exists).
Metropolis walk on integer real paths (N = 2k+2 vectors in Z^3, |coords| <= 1000), score = number of conflict pairs (check368.conflict_pairs);
one vector moved per step (each coordinate +- up to 150), temperature 0.3; moves creating a zero 3x3 minor among the vectors used by any
crossing test are rejected.  Every distinct visited state with >= 1 conflict pair is checked exactly by check368.check_pair (all steps
S1-S8) and by the global identity check (R2/C1/C2 on every crossing pair).  Pure standard library, exact integers.
usage: python3 walk368.py K SECONDS SEED OUT.json   (OUT keeps up to 300 conflict states, for re-checking with check368.py states)"""
import sys, os, json, random, time, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check368 as C

k, secs, seed, out = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
rng = random.Random(seed); N = 2 * k + 2

def score(g):
    try:
        cps, _ = C.conflict_pairs(g)
        # genericity on what the checks use: all tile crossings and both cycles need generic 4-sets of each parity face's labels
        return len(cps), cps
    except C.NonGeneric:
        return None, None

def generic(g):
    return all(C.det3(g[a], g[b], g[c]) != 0 for a in range(N) for b in range(a + 1, N) for c in range(b + 1, N))

while True:
    g = [tuple(rng.randint(-1000, 1000) for _ in range(3)) for _ in range(N)]
    if generic(g):
        break
cur, _ = score(g)
t0 = time.time(); steps = 0; seen = set(); tally = collections.Counter(); keep = []
while time.time() - t0 < secs:
    steps += 1
    l = rng.randrange(N)
    h = list(g); h[l] = tuple(max(-1000, min(1000, x + rng.randint(-150, 150))) for x in g[l])
    if any(C.det3(h[l], h[b], h[c]) == 0 for b in range(N) for c in range(b + 1, N) if l not in (b, c)):
        continue
    sc, cps = score(h)
    if sc is None:
        continue
    if sc >= cur or rng.random() < math.exp((sc - cur) / 0.3):
        g, cur = h, sc
        if sc and tuple(g) not in seen:
            seen.add(tuple(g))
            tally['states with conflict pairs'] += 1
            n, bad = C.global_identities(g)
            tally['crossing pairs (R2/C1/C2)'] += n; tally['identity failures'] += bad
            for (kind, s, t) in cps:
                ok, why = C.check_pair(g, kind, s, t)
                tally['%s pairs' % kind] += 1; tally['result ' + why] += 1
                if not ok:
                    keep.insert(0, {'g': [list(v) for v in g], 'fail': [kind, s, t, why]})
            if len(keep) < 300:
                keep.append({'g': [list(v) for v in g], 'pairs': cps})
tally['steps'] = steps; tally['max conflict pairs at end'] = cur
json.dump({'k': k, 'seed': seed, 'states': keep[:300]}, open(out, 'w'))
print('V=%d' % (N + 1), dict(sorted(tally.items())))
