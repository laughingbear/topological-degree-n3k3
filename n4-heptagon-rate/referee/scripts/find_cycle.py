# C4(b): find an explicit cycle of mean exactly 3/2 in some heptagon's exact span-1 chain, by SAT (own encoder):
# window of k columns (points 0..6, 7..7+k), heptagon in the half chi(0,2,3,4)=+, state of the last column point = state of
# the first (all 35 signs chi(T + c)), total gain >= 3k/2. Repeating the window gives arbitrarily long span-1 windows
# (each column constrains only its own 9-set; consecutive repetitions share the equal states), so every potential
# certificate at rate P/Q for a cube containing H needs  sum over the cycle (Q g - P) <= 0.
import sys, itertools, subprocess, os, json, random
sys.path.insert(0, '/home/claude/review42/work/scripts')
from lemmaS_test import setup, lit, chi, gpok, colgain
CAD = '/home/claude/review42/work/tools/cadical/build/cadical'
k = int(sys.argv[1]); T = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
extra = json.loads(sys.argv[4]) if len(sys.argv) > 4 else {}
pts, subs, vid, rels = setup(k)
n = len(subs); cl = []
def new():
    global n; n += 1; return n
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
# periodic states
for Tr in itertools.combinations(range(7), 3):
    u, v = vid[Tr + (7,)], vid[Tr + (7 + k,)]
    cl += [[-u, v], [u, -v]]
cl.append([vid[(0, 2, 3, 4)]])
for S, s in extra.items():          # optional fixed heptagon signs
    cl.append([vid[tuple(json.loads(S))] * s])
# sinks: P -> sink(+), sink(-) -> N ; sum P + sum notN >= T + 5k  via simple sequential counter
lits = []
for q in range(1, k + 1):
    J, K = 6 + q, 7 + q
    for r in range(1, 6):
        G = (r, r + 1, J, K); g = lit(vid, G); subsl = [lit(vid, G[:i] + (0,) + G[i + 1:]) for i in range(4)]
        P = new(); N = new()
        cl.append([-P, g]); cl += [[-P, -s] for s in subsl]; cl.append([g] + [-s for s in subsl] + [N])
        lits += [P, -N]
need = T + 5 * k
prev = {}
for t, l in enumerate(lits, 1):
    cur = {}
    for v in range(1, min(t, need) + 1):
        y = new(); cur[v] = y; a = prev.get(v); b = prev.get(v - 1) if v > 1 else None
        if v == 1: cl.append([-y] + ([a] if a else []) + [l])
        else: cl.append([-y] + ([a] if a else []) + [b]); cl.append([-y] + ([a] if a else []) + [l])
    prev = cur
cl.append([prev[need]])
fn = f'/tmp/cyc_{os.getpid()}.cnf'
with open(fn, 'w') as f:
    f.write(f'p cnf {n} {len(cl)}\n'); f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
r = subprocess.run([CAD, '-q', '--seed=%d' % seed, fn], capture_output=True, text=True); os.remove(fn)
if r.returncode != 10:
    print("no model, rc", r.returncode); sys.exit(1)
sig = {}
for line in r.stdout.splitlines():
    if line.startswith('v'):
        for t in map(int, line.split()[1:]):
            if t and abs(t) <= len(subs): sig[abs(t)] = 1 if t > 0 else -1
assert all(gpok(sig, vid, rr) for rr in rels)
g = [colgain(sig, vid, 6 + q, 7 + q) for q in range(1, k + 1)]
per = all(sig[vid[Tr + (7,)]] == sig[vid[Tr + (7 + k,)]] for Tr in itertools.combinations(range(7), 3))
hept = sum(1 << i for i, S in enumerate(itertools.combinations(range(7), 4)) if sig[vid[S]] > 0)
print(f"k={k} gains {g} total {sum(g)} periodic {per} GP ok; heptagon mask (rate.c bit order) {hept}")
out = {'k': k, 'gains': g, 'hmask': hept, 'chi': {','.join(map(str, S)): sig[vid[S]] for S in subs}}
json.dump(out, open(f'/home/claude/review42/work/c4/cycle_k{k}_T{T}_s{seed}.json', 'w'))
