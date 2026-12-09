# Own check of the referee's all-GP witnesses: build the GP clauses with the PROJECT's generator (p296_lib.Window, rows=0, every 6-subset
# of the point set), evaluate them on the witness signs, and recompute the column gains with the Window cell definition.
import sys, json, itertools
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'code')); import p296_lib as L
for fn in sys.argv[1:]:
    d = json.load(open(fn)); pts = sorted(d['points']); m = {tuple(map(int, k.split(','))): v for k, v in d['chi_sorted_4sets'].items()}
    win = L.Window(pts, list(itertools.combinations(pts, 6)), rows=0)
    val = {win.var[S]: (m[S] > 0) for S in win.var}                       # variable true <-> chi(sorted) = +1
    bad = sum(1 for c in win.cl if not any(val[abs(l)] == (l > 0) for l in c))
    chi = lambda t: L.psign(t) * m[tuple(sorted(t))]
    C = [p for p in pts if p >= 8]; gains = []
    for i in range(len(C) - 1):
        g = 0
        for r in range(1, 7):
            G = (r, r + 1, C[i], C[i + 1]); v = chi(G)
            if all(chi(G[:a] + (0,) + G[a + 1:]) == -v for a in range(4)): g += v
        gains.append(g)
    print(fn.split('/')[-1], 'points', len(pts), 'clauses', len(win.cl), 'violated', bad, 'gains', ''.join(map(str, gains)), 'word', d['word'],
          'OK' if bad == 0 and ''.join(map(str, gains)) == d['word'] else 'FAIL', flush=True)
