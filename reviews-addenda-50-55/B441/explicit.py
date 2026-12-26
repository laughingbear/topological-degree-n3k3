import itertools,pickle,os
from rulecheck import bad
def base(m):
    S={(x,x) for x in range(1,m+1)}
    lo=2
    for i in range(2,m-1,2):
        S|={(m-1,m-1-i),(m,m-i),(m-1-i,m-1),(m-i,m)}
    return S
for m in (6,8,10,12):
    S=sorted(base(m));B=[t for t in itertools.combinations(S,3) if bad(t)]
    best=None
    for r in (1,2,3):
        H=[set(x) for x in itertools.combinations(S,r) if all(set(x)&set(t) for t in B)]
        if H: best=(r,H[:6]);break
    print(m,len(S),3*m-4,'bad',len(B),'remove',best)
