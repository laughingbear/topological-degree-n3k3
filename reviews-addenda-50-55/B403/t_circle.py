import random,time
from shapes import *
rng=random.Random(8);t0=time.time();found={};fan=[0,0];n=0;ex=None
def score(s,v,x,y,cc,surf):
    bad=0;n5=nx=0
    for T in cc:
        S=(v,)+T;l=[s.lam(S,i) for i in range(5)];p=[i for i in range(5) if l[i]>0]
        if len(p)==5:n5+=1
        elif len(p)==1 and p[0]>0 and all(tuple(sorted((v,)+tuple(z for z in T if z!=T[i-1]))) not in surf for i in range(1,5) if l[i]<0): nx+= T[p[0]-1] in(x,y)
        else: bad+=1
    return bad,n5,nx
while time.time()-t0<240:
    V=rng.choice([8,9,10]);X=grow(V,rng,neigh=False)
    try:s=Shape(X,[tuple(rng.randint(-99,99) for _ in range(4)) for _ in X])
    except ValueError: continue
    holes={v:[T for T in C(range(V),4) if any(len(B)==1 and v in B for B in s.B[T])] for v in range(V)}
    for v in range(V):
        E=set(frozenset(e) for T in holes[v] for e in C(T,2))-s.edges
        for t in range(V): # fan identity n1-n3=2-2i, all fans
            if t==v or frozenset((v,t)) not in s.edges: continue
            tr=[T for T in holes[v] if t in T];k=len(ring(s,v,t));
            js=[sum(tuple(sorted((v,)+tuple(z for z in T if z!=w))) not in s.surfset for w in T if w!=t) for T in tr];i=sum(t in e for e in E)
            fan[0]+=1;fan[1]+=not(js.count(1)-js.count(3)-2*0==2-2*i+2*js.count(0) if k>3 else True) or len(tr)!=k-2+2*i
        for e in E:
            x,y=sorted(e);cc=[T for T in holes[v] if x in T and y in T]
            out=sum(tuple(sorted((v,z)+tuple(w for w in T if w not in(x,y)))) not in s.surfset for T in cc for z in(x,y))
            if out<1: continue
            n+=1
            W=[tuple(rng.randint(-99,99) for _ in range(4)) for _ in X];best=None
            for st in range(250):
                W2=list(W);a=rng.randrange(V);W2[a]=tuple(rng.randint(-99,99) for _ in range(4))
                try:
                    s.c4={S:(1 if (d:=det([W2[i] for i in S]))>0 else -1) for S in C([v,x,y]+sorted(set(z for T in cc for z in T)-{x,y}),4)} if 0 else s.c4
                    for S in C(range(V),4):
                        if a in S or best is None:
                            d=det([W2[i] for i in S]); 
                            if d==0: raise ValueError
                            s.c4[S]=1 if d>0 else -1
                except ValueError: best=None;continue
                b,n5,nx=score(s,v,x,y,cc,s.surfset);sc=b-(.5 if nx else 0)
                if best is None or sc<=best: best=sc;W=W2
                else:
                    for S in C(range(V),4):
                        if a in S: s.c4[S]=1 if det([W[i] for i in S])>0 else -1
                if b==0:
                    k=(len(cc),n5,nx);found[k]=found.get(k,0)+1
                    if nx and ex is None: ex=(X,W2,v,x,y,cc)
                    if nx: break
print('new pairs tried',n,'all clean circles found (t,#5,#x):count',found);print('fan identity tests',fan);print(ex)
