from my import *
from collections import Counter
for r in (5,8,13):
    S=10**6
    f=lambda R,th:(round(R*math.cos(th)),round(R*math.sin(th)))
    Q=[f(S,2*math.pi*i/r) for i in range(r)]
    P=[(2*S+i,*f(2*S,2*math.pi*i/r+math.pi/r)) for i in range(r)]
    W=[(0,0,0),(S,0,0)]
    V=vecs(P,W,[4,1],Q); c=changes(V)
    mem=[(a,x,j) for a in range(r) for x in (0,1) for j in range(r) if member(V,a,x,j)]
    # matching: each (x,j) once,(a,x) once,(a,j) once: exact backtracking
    opts={(x,j):[a for a,xx,jj in mem if (xx,jj)==(x,j)] for x in (0,1) for j in range(r)}
    keys=sorted(opts,key=lambda k:(k[1],k[0]))
    def rec(i,ax,aj,f):
        if i==len(keys): return f
        x,j=keys[i]
        for a in opts[x,j]:
            if (a,x) not in ax and (a,j) not in aj:
                g=rec(i+1,ax|{(a,x)},aj|{(a,j)},f+[(a,x,j)])
                if g: return g
    fam=rec(0,frozenset(),frozenset(),[])
    print(r,'changes',len(c),'per row',sorted(Counter(k[3] for k in c).values()),'per cell',sorted(Counter(k[0] for k in c).values()),'faces',len(mem),'family',fam and len(fam),fam and disjoint(fam),
      'equal speeds t=1,2,3,4,8:',[len(changes(vecs(P,W,[t,t],Q))) for t in (1,2,3,4,8)])
