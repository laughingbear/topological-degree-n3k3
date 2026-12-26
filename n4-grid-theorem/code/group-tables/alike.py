# how alike are the 2x2 windows (all steps) of the real grids? 35 signs each, points in the order a-,a0,a+,b,b',c,c'
import json,itertools as I,collections,sys
from lib import det
def go(fn,p,m,nm):
    s=json.load(open('../atlas/shapes/'+fn));R=s['rays4'];M={tuple(t) for t in s['members']}
    B=lambda j:R[j];C=lambda k:R[p+k];A=lambda i:R[p+m+i+m-1]
    vec={}
    for d in range(1,max(p,m)):
        for j in range(p-d):
            for k in range(m-d):
                w=[A(j-k-d),A(j-k),A(j-k+d),B(j),B(j+d),C(k),C(k+d)]
                vec[d,j,k]=tuple((lambda x:(x>0)-(x<0))(det([w[i] for i in f])) for f in I.combinations(range(7),4))
    c=collections.Counter(vec.values());best=None
    for d1,d2 in I.permutations(range(1,p),2):
        for j in range(p-d1-d2):
            for k in range(m-d1-d2):
                W=[vec[d1,j+x*d2,k+y*d2] for x in(0,1) for y in(0,1)]+[vec[d2,j+x*d1,k+y*d1] for x in(0,1) for y in(0,1)]
                bad=sum(min(z.count(1),z.count(-1)) for z in zip(*W));best=min(best,bad) if best is not None else bad
    print(nm,'windows',len(vec),'different sign lists',len(c),'largest set of equal ones',c.most_common(1)[0][1],'| best 4x4 part: signs to change until its eight windows agree',best,'of 280',flush=True)
for i in range(1,8):go('GRID-6x8-48-%d.json'%i,6,8,'6x8 no.%d'%i)
go('GRID-5x9-45.json',5,9,'5x9')
g=json.load(open('../atlas/shapes/grid47.json'));print({k:(v if not isinstance(v,list) else v[:3]) for k,v in g.items()})
