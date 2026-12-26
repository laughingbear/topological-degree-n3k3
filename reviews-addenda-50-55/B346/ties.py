# one level: lines n.eta>=-c in the plane, many equal/opposite directions; exact
from fractions import Fraction as F
from itertools import combinations
from functools import cmp_to_key
import random
rng=random.Random(5);cr=lambda a,b:a[0]*b[1]-a[1]*b[0];dt=lambda a,b:a[0]*b[0]+a[1]*b[1]
half=lambda a:0 if a[1]>0 or(a[1]==0 and a[0]>0) else 1
worst=F(0);st=dict(same=0,opp=0,corner=0,polys=0);dbl=0
for it in range(20000):
    m=rng.randint(2,9);k=rng.randint(1,3);Z=[]
    for _ in range(m):
        while True:
            n=(rng.randint(-k,k),rng.randint(-k,k))
            if n!=(0,0):break
        Z.append((n,rng.randint(0,3)))
    idx=sorted(range(m),key=cmp_to_key(lambda i,j:(half(Z[i][0])-half(Z[j][0])) or (-1 if cr(Z[i][0],Z[j][0])>0 else 1 if cr(Z[i][0],Z[j][0])<0 else i-j)))
    pos={z:i for i,z in enumerate(idx)};val=lambda z,e:dt(Z[z][0],e)+Z[z][1]
    fs=[]
    for a,b in combinations(range(m),2):
        na,nb=Z[a][0],Z[b][0];D=cr(na,nb);oth=[z for z in range(m) if z not in(a,b)]
        if D:
            e=(F(-Z[a][1]*nb[1]+Z[b][1]*na[1],D),F(-na[0]*Z[b][1]+nb[0]*Z[a][1],D))
            assert val(a,e)==0==val(b,e)
            if all(val(z,e)>0 for z in oth): fs.append((a,b) if D>0 else (b,a));st['corner']+=1
        else:
            N=dt(na,na);p=(F(-Z[a][1]*na[0],N),F(-Z[a][1]*na[1],N));d=(-na[1],na[0])
            if val(b,p)!=0: continue
            lo,hi=None,None;ok=True
            for z in oth:
                c,s=val(z,p),dt(Z[z][0],d)
                if s==0: ok&=c>0
                elif s>0: lo=max(lo,F(-c)/s) if lo is not None else F(-c)/s
                else: hi=min(hi,F(-c)/s) if hi is not None else F(-c)/s
            if ok and (lo is None or hi is None or lo<hi):
                if dt(na,nb)>0: st['same']+=1;fs.append((a,b) if pos[a]<pos[b] else (b,a))
                else: st['opp']+=1;fs.append((a,b)); assert True;opp=len(fs)
                if dt(na,nb)<0: fs[-1]=(a,b,'o')
    if any(len(f)==3 for f in fs): assert len(fs)==1; dbl+=1
    used=[0]*m
    for f in fs:
        i=(pos[f[0]]+1)%m
        while i!=pos[f[1]]: used[i]+=1;i=(i+1)%m
    assert max(used)<=1; st['polys']+=bool(fs)
print('ties test ok',st,'levels with an opposite pair',dbl)
# Theorem 2: member with opposite gradients, not of type (i) or (ii)
# f=s, g=-2s, hubs (t,h)=(1,0),(1/4,1), point s=0
f=lambda s:s
g=lambda s:-2*s
print('F_x(0)',f(0)+g(0)-0,'F_x2(0)',f(0)+F(1,4)*g(0)-1,'grad F_x = 1-2 =',1-2,' {f>=0,g>=0} = line s=0')
