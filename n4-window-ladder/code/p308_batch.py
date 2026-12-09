# P308: run the direct SAT test on all 21 residual words (sum >= 16) and, as a non-vacuity control, on every bound-compatible word of sum 15.
import sys, itertools, time, json
from pysat.solvers import Cadical153
import p308_direct as D
L = {1: 3, 2: 6, 3: 7, 4: 10, 5: 11, 6: 14}
def ok(w):
    n = len(w)
    for k, b in L.items():
        for i in range(n - k + 1):
            if sum(w[i:i + k]) > b: return False
    for i in range(n - 1):
        if w[i] == 3 and w[i + 1] == 3:
            if i + 2 < n and w[i + 2] > 1: return False
            if i - 1 >= 0 and w[i - 1] > 1: return False
    return True
target = int(sys.argv[1])
ws = [w for w in itertools.product(range(4), repeat=7) if sum(w) == target and ok(w)] if target <= 15 else \
     [w for w in itertools.product(range(4), repeat=7) if sum(w) >= 16 and ok(w)]
res = {}
for w in ws:
    t0 = time.time(); cl, nv, var, SP, SN = D.build(list(w)); so = Cadical153(bootstrap_with=cl); r = so.solve()
    res[''.join(map(str, w))] = {"sat": r, "s": round(time.time() - t0, 2)}
    if r:
        m = set(l for l in so.get_model() if l > 0)
        res[''.join(map(str, w))]["witness"] = ' '.join(''.join('+' if SP[(c, q)] in m else ('-' if SN[(c, q)] in m else '.') for q in range(1, 7)) for c in range(7))
    so.delete()
json.dump(res, open(f"p308/p308_direct_sum{target}.json", "w"), indent=1)
print(f"target {target}: {len(ws)} words, SAT {sum(v['sat'] for v in res.values())}, UNSAT {sum(not v['sat'] for v in res.values())}, max time {max(v['s'] for v in res.values())}s")
for k, v in res.items():
    if v["sat"]: print("  SAT", k, v["witness"])
