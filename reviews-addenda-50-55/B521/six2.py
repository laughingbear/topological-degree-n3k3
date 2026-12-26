import numpy as np
from fractions import Fraction as Fr
from lp import *; import trace as T_
rng=np.random.default_rng(8); from collections import Counter
F=lambda x:Fr(float(x)).limit_denominator(10**7)
ST=dict(conf=0,arc=0,pairs=0,maxruns=0,maxhub=0,L1=0,L1fail=0,L2max=0,L2fail=0)
done=1;best=Counter()
for rep in range(400):
    w='ababab';k=int(rng.integers(2,5)); G=None
    n,b,h,G=search(w,k,3,rng)
    if not h: continue
    m,x=lp(w,*G); H,al,be,T=G
    al,be=F(al),F(be); H=[F(z) for z in H]; T=[F(z) for z in T]; x=[F(z) for z in x[:-1]]
    p=tuple(x[0:3]); ps=(p[0]+x[3],p[1]-al*x[3],p[2]); q=tuple(x[4:7]); qs=(q[0]+x[7],q[1]-be*x[7],q[2])
    P=[p,ps];Q=[q,qs];X=[]
    for i,c in enumerate(w):
        v=((al if c=='a' else be)*H[i],H[i]); val,g1,g2=x[8+3*i:11+3*i]; pc=(g1,g2,val-g1*v[0]-g2*v[1])
        if c=='a': Q.append(pc); u,ww=T_.ev(p,v),val
        else: P.append(pc); u,ww=val,T_.ev(q,v)
        X.append((T[i],u+T[i]*ww))
    P=[(a,b_,c) for a,b_,c in P]
    if not(all(a>0 and b_>0 for a,b_,_ in P) and all(a>0>b_ for a,b_,_ in Q)): best['sign']+=1; continue
    try: S=T_.trace(P,Q,X)
    except T_.Tie: best['tie']+=1; continue
    word=''
    for a,b_ in zip(S,S[1:]):
        if {a[0],b_[0]}=={0,1}: word+='a'
        if {a[1],b_[1]}=={0,1}: word+='b'
    best[T_.runs(word)]+=1
    T_.check(P,Q,X,ST)
    if T_.runs(word)>=6 and not done: done=1; print('exact 6 runs:',word,'P',P,'Q',Q,'X',X)
    if rep>60 : break
print(best,ST)
