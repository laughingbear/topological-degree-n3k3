from comb import S
from itertools import combinations
from collections import Counter
beta=lambda L: sum(1 for d in Counter(frozenset(x) for f in L for x in combinations(f,2)).values() if d!=4)
loc={0:[(-10,-9,-8,1),(-10,-8,-1,1),(-5,-4,-3,-1),(-2,-1,7,8),(1,2,9,10),(1,3,4,5)],
 1:[(-9,-8,-7,-1),(-9,-7,-1,1),(-5,-4,-2,1),(-5,-2,-1,1),(-3,-2,1,2),(-2,-1,1,2),(-2,-1,2,3),(-1,1,2,5),(-1,2,4,5)]}
skip={0:{-10,-9,-4,-3,-2,-1,0,1,2,3},1:{-9,-8,-5,-4,-3,-2,-1,0,1,2,3,4,8}}
for V in range(24,122,2):
    L=[frozenset((x+1)%V for x in f) for f in S(V,V-9)]; r=[]
    for A in(0,1):
        k=[f for f in L if A not in f]; H=[frozenset((x+A)%V for x in f) for f in loc[A]]
        for j in range(-(V//2),V-V//2):
            if j not in skip[A]: H.append(frozenset((x+A)%V for x in(-1,1,j,j+1)))
        N=k+H; c=Counter(frozenset(t) for f in N for t in combinations(f,3))
        r.append((len(H)==V-4,set(c.values())=={2},len(set(N))==len(N),beta(L)-beta(N)))
    print(V,r)
