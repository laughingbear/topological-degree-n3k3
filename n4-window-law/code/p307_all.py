# P307: driver - all families for the FIVE-column law at rung 3 (2j = 6):  three consecutive columns <= 7 (P306) leaves nine words of
# sum >= 12; each lies in a family "columns S are full, the free columns gain >= T in total" (T = 12 - 3|S|):
FAMILIES = [((2, 4, 5), 3), ((1, 4, 5), 3), ((1, 2, 5), 3), ((1, 2, 4), 3), ((1, 5), 6), ((1, 4), 6), ((2, 5), 6)]
import sys, itertools, time
import p307_lazy as Z
def configs(R=6, K=5):
    j = R // 2; out = []
    for S, T in FAMILIES:
        for gs in itertools.product(range(j + 1), repeat=len(S)):
            cols = [None] * K
            for s, g in zip(S, gs): cols[s - 1] = g
            if any(cols[k] is not None and cols[k+1] is not None and {cols[k], cols[k+1]} != {0, j} for k in range(K - 1)): continue
            out.append((cols, T))
    return out
if __name__ == "__main__":
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 160; t0 = time.time(); cf = configs(); done = 0
    w, nw = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, 1)
    for idx, (cols, T) in enumerate(cf):
        if idx % nw != w: continue
        left = budget - (time.time() - t0)
        if left < 8: break
        import os
        tag = '_'.join('x' if g is None else str(g) for g in cols); fn = f"p307_lazy_R6_{tag}_T{T}.jsonl"
        if os.path.exists(fn) and any('"done"' in l for l in open(fn)): done += 1; continue
        if Z.run(6, cols, T, tmax=left - 6): done += 1
    print(f"configurations complete: {done} of {len(cf)} [{time.time()-t0:.0f}s]")
