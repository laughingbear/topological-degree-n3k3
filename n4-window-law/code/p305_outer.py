# P305: "j x j" with ALL full outer columns (a full column alone = j non-adjacent + sinks: j+1 patterns, not only the checkerboards).
# For every pair (first, third): max gain of the middle column, and the gain-max middle patterns.
import sys, itertools, time, json
import p302_patterns as P
def fulls(R):
    j = R // 2; out = []
    for g in range(j + 1):          # rows 1,3,..,2g-1 then 2g+2, 2g+4, ..., 2j
        rows = [2*t + 1 for t in range(g)] + [2*t for t in range(g + 1, j + 1)]
        out.append(tuple(1 if i in rows else 0 for i in range(1, R + 1)))
    return out
if __name__ == "__main__":
    R = int(sys.argv[1]); shapes = 'n' not in sys.argv; FP = fulls(R); t = time.time()
    so, assume = P.pattern_solver(R, 3, P.FULL(R), shapes); res = {}
    pats = sorted(itertools.product((-1, 0, 1), repeat=R), key=lambda p: -sum(p))
    for f in FP:
        for th in FP:
            best = None; tops = []
            for p in pats:
                g = sum(p)
                if best is not None and g < best: break
                if g < 1 and best is None: best = "<=0"; break
                if so.solve(assumptions=assume([f, p, th])): best = g; tops.append(P.nm(p))
            res[P.nm(f) + " x " + P.nm(th)] = (best, tops)
            print(f"  {P.nm(f)} x {P.nm(th)}: max middle gain {best}  {tops[:6]}", flush=True)
    print(f"R={R} shapes={shapes} [{time.time()-t:.0f}s]")
    json.dump(res, open(f"p305_outer_R{R}_{'sh' if shapes else 'nosh'}.json", "w"))
