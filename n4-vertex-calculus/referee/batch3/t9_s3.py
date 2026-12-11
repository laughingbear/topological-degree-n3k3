"""S3: vertex form fx(v) = 2 fixQ - 2 w_v + 2h - slack + deficit'(v), slack = Vh - 4deg (odd V: h=k, slack=F-4deg)."""
import sys, glob, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *
rng = np.random.default_rng(8); bad = 0; tot = 0
maps = [random_map(V, rng) for V in (7, 8, 9, 10, 11, 12, 13) for _ in range(12)]
maps += [orient(np.load(f)) for f in glob.glob('/home/claude/pkg/batch3-review-2026-12-10/code/p344/*.npy')]
for C in maps:
    V = len(C); h = h_of(V); d = degree(C); slack = V * h - 4 * d
    for v in range(V):
        st = vertex_stats(C, v); w = link_degree(C, v, rng=rng); tot += 1
        bad += (st['fx'] != 2 * st['fixQ'] - 2 * w + 2 * h - slack + st['deficit'])
print(f"vertex-form identity: {tot - bad}/{tot} vertices OK (odd and even V; even V with h, slack = Vh - 4deg)")
