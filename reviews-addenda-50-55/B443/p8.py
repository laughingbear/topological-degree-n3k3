# P8 as worded: tiny clusters, distances from the plane all different -> at most (3m-1)/2 members. m=2: at most 2. Search 3 or 4.
import random, time, re
from fractions import Fraction as F
from itertools import combinations
src=open('small.py').read(); i=src.index('# exact solver'); j=src.index('rp=lambda'); exec(src[i:j])
random.seed(11)
base=[(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]
res={}
ex=None
for D in (100,1000,10**6):
  for scale in ('equal','spread'):
    n=0;h3=0;h4=0;t0=time.time()
    while time.time()-t0<14:
        n+=1; pt={}
        for g in range(3):
            for i in (0,1):
                e=0 if scale=='equal' else random.randint(0,7)
                hh=F(random.choice([-1,1])*random.randint(300,999),1000*10**e)
                pt[g,i]=(base[g][0]+F(random.randint(-99,99),100*D),base[g][1]+F(random.randint(-99,99),100*D),hh/D,F(1))
        M=[(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
        if any(pt[g,0][2]==pt[g,1][2] for g in range(3)): continue
        T=[[pt[g,s[g]] for g in range(3)] for s in M]
        cr=[[False]*4 for _ in range(4)]
        for x,y in combinations(range(4),2): cr[x][y]=cross(T[x],T[y])
        b=max((k for k in (1,2,3,4) if any(not any(cr[x][y] for x,y in combinations(S,2)) for S in combinations(range(4),k))))
        if b>=3:
            h3+=1
            if b==4: h4+=1
            if ex is None or (D>ex[0]): ex=(D,scale,b,{k:tuple(map(str,v[:3])) for k,v in pt.items()},cr)
    print("size 1/%d"%D,scale,"samples",n,"with 3 members",h3,"with 4",h4,flush=True)
print(ex)
