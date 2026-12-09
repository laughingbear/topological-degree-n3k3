# c6_break_R3.py -- same search restricted to polygons in R^3 (all vertices in an open hemisphere of S^3).  usage: c6_break_R3.py n R steps
import sys, json, time, numpy as np
sys.path.insert(0, 'scripts'); import search
n = int(sys.argv[1]); R = int(sys.argv[2]); steps = int(sys.argv[3]); out = {}; t0 = time.time()
for m in range(3, 9):
    best, bA, bB = search.anneal(n, m, R=R, steps=steps, seed=31 * m, hemi=True)
    for stage in range(2):
        o = np.argsort(-best)[:max(20, R // 50)]; idx = np.resize(o, R)
        best, bA, bB = search.anneal(n, m, R=R, steps=steps, seed=97 * m + stage, A0=bA[idx], B0=bB[idx], T0=0.35, T1=0.02, hemi=True)
    i = int(np.argmax(best)); ds, fa, md = search.verify(bA[i], bB[i]); allv = np.vstack([bA[i], -bB[i]])
    v, c = np.unique(best, return_counts=True)
    out[m] = dict(best=int(best.max()), hist=dict(zip(v.tolist(), c.tolist())), A_R3=(bA[i][:, 1:] / bA[i][:, :1]).tolist(), B_R3=(bB[i][:, 1:] / bB[i][:, :1]).tolist(), A=bA[i].tolist(), Bprime=bB[i].tolist(), joindeg=ds, fan=fa, min_abs_det=float(md), min_x1=float(allv[:, 0].min()))
    print(f'R^3 search n={n} m={m}: largest lk found {int(best.max())}; histogram {out[m]["hist"]}; recount join degree {ds}, fan {fa}; min x1 {allv[:, 0].min():.3f}; min|det| {md:.1e}  [{time.time() - t0:.0f}s]', flush=True)
    json.dump(out, open(f'c6_break_R3_n{n}.json', 'w'))
