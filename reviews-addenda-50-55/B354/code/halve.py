# halving: every pair separated at most once, in configurations with a separating basis; each p, q in 2 configurations per step
import random
from collections import Counter
from b354 import Fr
R=random.Random(5)
det=lambda a,b:a[0]*b[1]-a[1]*b[0]
up=lambda g:g if (g[1]>0 or (g[1]==0 and g[0]>0)) else (-g[0],-g[1])
import functools
for T in range(300):
    n,m=R.randint(1,25),R.randint(2,25);S={}
    while len(S)<n+m:
        g=(R.randint(-60,60),R.randint(-60,60))
        if g!=(0,0): S[Fr(up(g)[0],up(g)[1]) if up(g)[1] else 'h']=g
    V=list(S.values());R.shuffle(V);P,Q=V[:n],V[n:]
    key=functools.cmp_to_key(lambda a,b:-1 if det(up(a),up(b))>0 else 1)
    blocks=[(sorted(P,key=key),sorted(Q,key=key))];sep=Counter()
    I=R.randint(1,5)
    for i in range(1,I+1):
        new=[];use=Counter();nc=0
        for Pb,Qb in blocks:
            h=(len(Qb)+1)//2;QL,QR=Qb[:h],Qb[h:]
            if not QR: new+= [(Pb,Qb)];continue
            PL=[p for p in Pb if det(up(p),up(QR[0]))>0 and key(p)<key(QR[0])];PR=[p for p in Pb if p not in PL]
            # cut placed just before QR[0]
            new+=[(PL,QL),(PR,QR)]
            for A,B in((PL,QR),(PR,QL)):
                for s in(1,-1):
                    for t in(1,-1):
                        C=[p for p in A if up(p)==(s*p[0],s*p[1])];D=[q for q in B if up(q)==(t*q[0],t*q[1])];nc+=1
                        for z in C+D:use[z]+=1
                        for p in C:
                            for q in D: sep[p,q]+=1
                        if C and D:  # basis e,d: all det(up p,up q) of one sign => separated from D and -D
                            sg={det(up(p),up(q))>0 for p in C for q in D};assert len(sg)==1
                            # (+) coordinates exist: explicit search among combinations of extreme rays
                            c=sorted(C,key=key);d=sorted(D,key=key)
                            cand=[(-r[1]*k,r[0]*k) for k in(1,-1) for a in(c[0],c[-1]) for b in(d[0],d[-1]) for w in(1,-1) for r in[(a[0]*1000+w*b[0],a[1]*1000+w*b[1]),(a[0]+1000*w*b[0],a[1]+1000*w*b[1]),(a[0]+w*b[0],a[1]+w*b[1])]]
                            dot=lambda x,y:x[0]*y[0]+x[1]*y[1]
                            E=[x for x in cand if all(dot(x,p)>0 for p in C) and all(dot(x,q)>0 for q in D)]
                            G=[x for x in cand if all(dot(x,p)>0 for p in C) and all(dot(x,q)<0 for q in D)]
                            assert E and G and det(E[0],G[0])!=0
        assert nc<=4*2**i and all(v<=2 for v in use.values())
        blocks=new
    rest={(p,q) for a,b in blocks for p in a for q in b}
    assert max(sep.values(),default=1)==1 and not(rest&set(sep)) and len(rest)+len(sep)==n*m and len(rest)<=n*(m/2**I+1)
print('halving ok')
