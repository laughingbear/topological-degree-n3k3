import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# Does the 4-ordering sum (block up, block down, + reverses; Z after the block) give floor(max/4) <= floor(h(V-2-h)/2)?  grid over V, l, k
import sys, itertools
from ords import summax, blockorders
V=int(sys.argv[1])
b=(V-3)//2
for l in range(2,b+2):
    for k in range(0,b+2-l):
        if k>0 and l+3+2*k>V-2: continue
        K=list(range(l))
        # spread Z evenly in y+l+2 .. y-3 (distance >= 3 from the block, pairwise non-adjacent)
        free=list(range(l+2,V-2))
        if k and len(free)<2*k-1: continue
        Z=[free[round(i*(len(free)-1)/max(1,k-1))] for i in range(k)] if k>1 else ([free[len(free)//2]] if k==1 else [])
        if any((a-c)%V in (1,V-1) for a,c in itertools.combinations(Z,2)): continue
        h=l+k; q=h*(V-2-h)//2
        mx,m=summax(V, blockorders(K,Z,'two'))
        print(f'V={V} l={l} k={k} Z={Z}: 4-sum max {mx} -> S <= {mx//4}; target floor(h(V-2-h)/2) = {q}  {"OK" if mx//4<=q else "FAIL"}', flush=True)
