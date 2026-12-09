# P310: window ladder at rung 3 by the direct method. Words of K gains in 0..3 passing the certified window bounds (and Theorem 23.2);
# mode 'hi' = residual words with sum >= L+1 (must be UNSAT), mode 'eq' = controls with sum == L (expect some SAT). Encoding A (p308_direct).
import sys, itertools, json, time
from pysat.solvers import Cadical153
import p308_direct as D
LB = {1: 3, 2: 6, 3: 7, 4: 10, 5: 11, 6: 14, 7: 15, 8: 18, 9: 19, 10: 22, 11: 23}
def ok(w, L):
    n = len(w)
    for k, b in L.items():
        if k >= n: continue
        for i in range(n - k + 1):
            if sum(w[i:i + k]) > b: return False
    for i in range(n - 1):
        if w[i] == 3 and w[i + 1] == 3:
            if i + 2 < n and w[i + 2] > 1: return False
            if i - 1 >= 0 and w[i - 1] > 1: return False
    return True
if __name__ == "__main__":
    K, mode, cap = int(sys.argv[1]), sys.argv[2], float(sys.argv[3]); target = LB[K]; L = {k: b for k, b in LB.items() if k < K}
    ws = [w for w in itertools.product(range(4), repeat=K) if ok(w, L) and (sum(w) > target if mode == 'hi' else sum(w) == target)]
    fn = f"p308/p310_K{K}_{mode}.json"
    try: res = json.load(open(fn))
    except Exception: res = {}
    t0 = time.time()
    for w in ws:
        key = ''.join(map(str, w))
        if key in res: continue
        if time.time() - t0 > cap: break
        cl, nv, var, SP, SN = D.build(list(w)); so = Cadical153(bootstrap_with=cl); res[key] = so.solve(); so.delete()
    json.dump(res, open(fn, "w"))
    print(f"K={K} {mode}: words {len(ws)}, tested {len(res)}, SAT {sum(res.values())}, UNSAT {len(res)-sum(res.values())}")
