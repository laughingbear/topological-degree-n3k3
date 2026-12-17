# C5: numerical test of Lemma S on span-1 WINDOWS (not just single columns), referee's own code.
# Window: heptagon 0..6, column points 7..7+k. Sample GP-consistent span-1 sign maps with CaDiCaL (random unit cubes,
# some biased to high gain), apply  chi'(t) = -chi(pi(t))  with pi = identity on 0..6 and 7+i -> 7+k-i, and check:
#  (i) chi' satisfies every span-1 GP relation; (ii) gain'(column q) = gain(column k+1-q); (iii) heptagon signs negated;
#  (iv) state of new column point 7+i = - state of old 7+k-i.
import sys, itertools, random, subprocess, os
sys.path.insert(0, '/home/claude/review42/work/scripts')
from my9 import parity
CAD = '/home/claude/review42/work/tools/cadical/build/cadical'

def setup(k):
    pts = list(range(8 + k))
    subs = [S for S in itertools.combinations(pts, 4) if len([p for p in S if p >= 7]) <= 1 or
            (len([p for p in S if p >= 7]) == 2 and max(S) - min(p for p in S if p >= 7) == 1)]
    vid = {S: i + 1 for i, S in enumerate(subs)}
    def allowed6(six):
        cs = [p for p in six if p >= 7]
        return not cs or max(cs) - min(cs) <= 1
    rels = []
    for six in itertools.combinations(pts, 6):
        if not allowed6(six): continue
        for a, b in itertools.combinations(six, 2):
            x, y, z, w = [p for p in six if p not in (a, b)]
            rels.append((a, b, x, y, z, w))
    return pts, subs, vid, rels

def lit(vid, t):
    p = parity(t); v = vid[tuple(sorted(t))]
    return v if p > 0 else -v

def chi(sig, vid, t):
    l = lit(vid, t); return sig[abs(l)] * (1 if l > 0 else -1)

def gpok(sig, vid, r):
    a, b, x, y, z, w = r
    t1 = chi(sig, vid, (a, b, x, y)) * chi(sig, vid, (a, b, z, w))
    t2 = -chi(sig, vid, (a, b, x, z)) * chi(sig, vid, (a, b, y, w))
    t3 = chi(sig, vid, (a, b, x, w)) * chi(sig, vid, (a, b, y, z))
    return not (t1 == t2 == t3)

def colgain(sig, vid, J, K):
    g = 0
    for r in range(1, 6):
        G = (r, r + 1, J, K); s = chi(sig, vid, G)
        if all(chi(sig, vid, G[:i] + (0,) + G[i + 1:]) == -s for i in range(4)): g += s
    return g

def sample(k, pts, subs, vid, rels, seed, bias):
    rnd = random.Random(seed)
    n = len(subs); cl = []
    for r in rels:
        a, b, x, y, z, w = r
        pairs = [((a, b, x, y), (a, b, z, w), 1), ((a, b, x, z), (a, b, y, w), -1), ((a, b, x, w), (a, b, y, z), 1)]
        for target in (1, -1):
            opts = []
            for t, u, c in pairs:
                lu, lv = lit(vid, t), lit(vid, u)
                opts.append([(lu, lv), (-lu, -lv)] if c * target > 0 else [(lu, -lv), (-lu, lv)])
            for ch in itertools.product(*opts):
                cl.append([-l for pr in ch for l in pr])
    units = rnd.sample(range(1, n + 1), 12)
    for v in units: cl.append([v if rnd.random() < .5 else -v])
    if bias:  # force a few sinks of sign + (pick random rows/columns)
        for _ in range(bias):
            q = rnd.randint(1, k); r = rnd.randint(1, 5); J, K = 6 + q, 7 + q
            G = (r, r + 1, J, K); cl.append([lit(vid, G)])
            for i in range(4): cl.append([-lit(vid, G[:i] + (0,) + G[i + 1:])])
    fn = f'/tmp/lemS_{os.getpid()}.cnf'
    with open(fn, 'w') as f:
        f.write(f'p cnf {n} {len(cl)}\n'); f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    r = subprocess.run([CAD, '-q', '--seed=%d' % seed, fn], capture_output=True, text=True); os.remove(fn)
    if r.returncode != 10: return None
    sig = {}
    for line in r.stdout.splitlines():
        if line.startswith('v'):
            for t in map(int, line.split()[1:]):
                if t: sig[abs(t)] = 1 if t > 0 else -1
    return sig

def main():
    tot = ok = 0; gains = {}
    for k in (1, 2, 3, 4):
        pts, subs, vid, rels = setup(k)
        def pi(p): return p if p < 7 else 7 + k - (p - 7)
        for seed in range(60 if k < 4 else 40):
            sig = sample(k, pts, subs, vid, rels, 1000 * k + seed, bias=(seed % 3) * 2)
            if sig is None: continue
            assert all(gpok(sig, vid, r) for r in rels)
            # transformed map on the same variable set: chi'(S sorted) = -chi(pi(S))
            sig2 = {}
            for S in subs:
                sig2[vid[S]] = -chi(sig, vid, tuple(pi(p) for p in S))
            c1 = all(gpok(sig2, vid, r) for r in rels)
            g = [colgain(sig, vid, 6 + q, 7 + q) for q in range(1, k + 1)]
            g2 = [colgain(sig2, vid, 6 + q, 7 + q) for q in range(1, k + 1)]
            c2 = g2 == g[::-1]
            c3 = all(sig2[vid[S]] == -sig[vid[S]] for S in itertools.combinations(range(7), 4))
            c4 = all(sig2[vid[T + (7 + i,)]] == -sig[vid[T + (7 + k - i,)]] for T in itertools.combinations(range(7), 3) for i in range(k + 1))
            # half-space flip
            c5 = sig2[vid[(0, 2, 3, 4)]] == -sig[vid[(0, 2, 3, 4)]]
            tot += 1; ok += (c1 and c2 and c3 and c4 and c5)
            gains[sum(g)] = gains.get(sum(g), 0) + 1
            if not (c1 and c2 and c3 and c4 and c5): print("FAIL", k, seed, c1, c2, c3, c4, c5, g, g2)
    print(f"Lemma S window test: {ok} of {tot} sampled span-1 windows (k = 1..4) pass (i)-(iv) + half-space flip; total-gain distribution {sorted(gains.items())}")

if __name__ == "__main__": main()
