# t3_direct.py -- referee: direct max_{T''(B; D)} S_B for EVERY subset D of the arc (exhaustive), independent encoder, and comparison with
#  (a) the claimed bound  base + 2|D|  (base = V - 5 for the 3-block, 3b - 5 for the 4-block),
#  (b) the word-by-word chain bound  max_cases [ f + L^{x1} (x) W^{x1 x2} (x) ... (x) R^{xn} ]  from the referee tables (t3_tables.py pickle),
#  (c) max_{T'}(B) (T' is contained in T'' as a relation family, so max_{T''} <= max_{T'} for every D).
# Usage: python3 t3_direct.py tables.pkl out.jsonl V b0,b1,..  [maxD]
import sys, os, json, time, pickle, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_enc as RE
store = pickle.load(open(sys.argv[1], 'rb')); out = sys.argv[2]; V = int(sys.argv[3]); B = tuple(int(x) for x in sys.argv[4].split(',')); maxD = int(sys.argv[5]) if len(sys.argv) > 5 else 99
NEG = float('-inf'); b = (V - 3) // 2; base = V - 5 if len(B) == 3 else 3 * b - 5
F = set()
for u in B: F |= {(u - 1) % V, u, (u + 1) % V}
arc = sorted(set(range(V)) - F); assert arc == list(range(arc[0], V - 1)) and (V - 1) in F; n = len(arc)   # arc in chain order (block = V-1, 0, ..)
def vm(v, A): return [max((v[l] + A[l][k] for l in range(len(v))), default=NEG) for k in range(len(A[0]))]
def word_bound(x):
    best = NEG
    for c in store:
        T = c['T']; v = T['L1'] if x[0] else T['L0']
        for i in range(n - 1): v = vm(v, T[{(0, 0): 'W0', (1, 0): 'WL', (0, 1): 'WR', (1, 1): 'WLR'}[(x[i], x[i + 1])]])
        R = T['R1'] if x[-1] else T['R0']; best = max(best, c['level'] + max(a + r for a, r in zip(v, R)))
    return best
E0 = RE.Ref(V); E0.family_Tprime(B); tprime = RE.maximise2(E0, RE.add_slots(E0, B))[0]
t0 = time.time(); bad = 0; cnt = 0; hist = {}; gap = {}
for size in range(0, min(n, maxD) + 1):
    for D in itertools.combinations(arc, size):
        E = RE.Ref(V); E.family_T(B, drop=D); mx = RE.maximise2(E, RE.add_slots(E, B), start=tprime)[0]
        x = [1 if p in D else 0 for p in arc]; wb = word_bound(x); claim = base + 2 * size
        ok = mx <= wb <= claim and mx <= tprime; bad += not ok; cnt += 1
        hist.setdefault(size, {}).setdefault(mx - base, 0); hist[size][mx - base] += 1
        gap.setdefault(size, {}).setdefault(wb - mx, 0); gap[size][wb - mx] += 1
        if not ok: print('VIOLATION', V, B, D, mx, wb, claim, tprime, flush=True)
        open(out, 'a').write(json.dumps(dict(V=V, B=B, D=D, direct=mx, word_bound=wb, claim=claim, tprime=tprime, ok=ok)) + '\n')
print(json.dumps(dict(V=V, B=B, arc=n, subsets=cnt, violations=bad, base=base, max_Tprime=tprime, excess_over_base_by_size=hist, wordbound_minus_direct_by_size=gap, sec=round(time.time() - t0, 1))), flush=True)
