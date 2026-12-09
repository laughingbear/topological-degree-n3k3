
# c6_break.py -- try to BREAK C6: n-gon A (default hexagon), m-gon B, m = 3..8; annealing on the integer linking number with
# many parallel chains, then re-seeding all chains from the best ones (2 further stages).   usage: c6_break.py n R steps seeds [planar]
import sys, json, time, numpy as np
sys.path.insert(0, 'scripts'); import search
n = int(sys.argv[1]); R = int(sys.argv[2]); steps = int(sys.argv[3]); seeds = int(sys.argv[4]); planar = len(sys.argv) > 5
out = {}; t00 = time.time(); tag = f'n{n}' + ('_planar' if planar else '')
for m in range(3, 9):
    bestall = -99; rec = None; hist = {}
    for seed in range(seeds):
        best, bA, bB = search.anneal(n, m, R=R, steps=steps, seed=1000 * m + seed, planar=planar)
        for stage in range(2):
            o = np.argsort(-best)[:max(20, R // 50)]; idx = np.resize(o, R)
            best, bA, bB = search.anneal(n, m, R=R, steps=steps, seed=7000 * m + 10 * seed + stage, A0=bA[idx], B0=bB[idx], T0=0.35, T1=0.02, planar=planar)
        v, c = np.unique(best, return_counts=True); hist[seed] = dict(zip(v.tolist(), c.tolist()))
        if best.max() > bestall:
            i = int(np.argmax(best)); bestall = int(best.max()); ds, fa, md = search.verify(bA[i], bB[i]); rec = dict(A=bA[i].tolist(), Bprime=bB[i].tolist(), joindeg=ds, fan=fa, min_abs_det=float(md))
    out[m] = dict(best=bestall, hist=hist, witness=rec)
    print(f'n={n}{" planar" if planar else ""} m={m}: largest lk found {bestall}; C6/C4 bound {(n // 2) * (m // 2) if (planar or n != 6) else 3 * m // 2}; floor(n/2)*floor(m/2) = {(n // 2) * (m // 2)}; final histograms {hist}; recount: join degree {rec["joindeg"]}, fan {rec["fan"]}, min|det| {rec["min_abs_det"]:.1e}  [{time.time() - t00:.0f}s]', flush=True)
    json.dump(out, open(f'c6_break_{tag}.json', 'w'))
