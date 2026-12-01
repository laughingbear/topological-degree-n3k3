# consistency statement "h = 2: 2b-1 at odd V; 2b at even V, attained at even distance":
# best |S({x,x+d})| found on real maps by hill-climbing, by cyclic distance d.   usage: pairs.py SEED SECONDS
import sys, random, time
sys.argv = [sys.argv[0], 'NONE', sys.argv[1], sys.argv[2], '0', '-1']
import climb
from topdeg import *
for V in (7, 8, 9, 10, 12):
    b = (V - 3) // 2; res = {}
    for d in range(1, V // 2 + 1):
        Us = [1 << x | 1 << ((x + d) % V) for x in range(V)]
        def score(M):
            d0 = M.deg(); vals = [abs(d0 - M.deg(U)) for U in Us]; return (max(vals), sum(vals))
        best, C = climb.climb(V, score, climb.TT, target=V - 4 if d > 1 else None)
        res[d] = best[0]
    print(f'V={V} b={b}: best |S| for pairs at distance d: {res}   (Theorem P bound for d>=2: {V-4}; pattern-level values from the logs: adjacent {2*b-2 if V%2 else 2*b-1})', flush=True)
