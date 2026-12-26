# core of Theorem F'': one restriction, half-planes n.v>=c, tiny integer data full of ties, parallels, opposites
import random
from fractions import Fraction as F
from functools import cmp_to_key
def cr(a,b): return a[0]*b[1]-a[1]*b[0]
def dt(a,b): return a[0]*b[0]+a[1]*b[1]
def hf(a): return 0 if (a[1]>0 or (a[1]==0 and a[0]>0)) else 1
def cmpd(a,b):
    return hf(a)-hf(b) if hf(a)!=hf(b) else -((cr(a,b)>0)-(cr(a,b)<0))
def run(m,R,seed,zero):
    rd=random.Random(seed); H=[]
    while len(H)<m:
        n=(rd.randint(-R,R),rd.randint(-R,R))
        if n!=(0,0): H.append((n,0 if zero else -rd.randint(-1,2*R)))
    H.sort(key=cmp_to_key(lambda a,b:cmpd(a[0],b[0])))  # fixed cyclic order, ties by place
    mem=[]
    for i in range(m):
        for j in range(i+1,m):
            (a,ca),(b,cb)=H[i],H[j];D=cr(a,b);rest=[H[k] for k in range(m) if k not in(i,j)]
            if D:
                v=(F(ca*b[1]-cb*a[1],D),F(a[0]*cb-b[0]*ca,D))
                if all(dt(n,v)>c for n,c in rest): mem.append((i,j,'c'))
            else:
                # same line?
                if a[0]*cb!=b[0]*ca or a[1]*cb!=b[1]*ca: continue
                p0=(F(a[0]*ca,dt(a,a)),F(a[1]*ca,dt(a,a)));d=(-a[1],a[0]);lo=hi=None;ok=True
                for n,c in rest:
                    s=dt(n,d);r=c-dt(n,p0)
                    if s==0: ok&=(0>r)
                    elif s>0: lo=F(r)/s if lo is None else max(lo,F(r)/s)
                    else: hi=F(r)/s if hi is None else min(hi,F(r)/s)
                if ok and(lo is None or hi is None or lo<hi): mem.append((i,j,'e' if dt(a,b)>0 else 'o'))
    tot=0
    for i,j,k in mem:
        a,b=H[i][0],H[j][0]
        ins=(j-i-1) ; out=m-2-ins
        if k=='o': assert len(mem)==1; tot+=min(ins,out)
        elif k=='e':
            # inside the tie: walk through equal directions
            t=[q for q in range(m) if cr(H[q][0],a)==0 and dt(H[q][0],a)>0]; tot+=t.index(j)-t.index(i)-1
        else: tot+= ins if cr(a,b)>0 else out
    assert tot<=m,(H,mem)
    return len(mem),{k for *_,k in mem},tot
from collections import Counter
C=Counter();best=0
for s in range(60000):
    m=2+s%8; r=run(m,1+s%4,s,s%10==0)
    for k in r[1]: C[k]+=1
    best=max(best,F(r[2],m))
print('trials 60000 no violation; trials with corner/equal/opposite members',dict(C),'largest sum of reaches / m',best)
