from lib import *
import math
S=10**12
def build(m,n,real,Sset=None,eps=1e-5):
    Sset=set(range(n)) if Sset is None else set(Sset)
    cyc=[];C={}
    ga=lambda y:[round(S*z) for z in(math.cos(y),math.sin(y),math.cos(3*y),math.sin(3*y))]+[0]
    pairs=[]
    for i in range(m):
        y=math.pi*i+math.pi*i/m
        k=len(cyc); cyc.append(k); C[k]=ga(y)
        if i in Sset: cyc.append(k+1); C[k+1]=ga(y+eps); pairs.append((k,k+1))
    M=len(cyc); a,b=M,M+1; C[a]=[0]*4+[S]; C[b]=[0]*4+[-S]
    K=[]
    for j in range(M):
        for k in range(j+2,M):
            if (k+1)%M==j: continue
            f=(j,j+1,k,(k+1)%M)
            K.append(f+(a,)); K.append((f[1],f[0])+f[2:]+(b,))
    assert closed_oriented(K)
    u=rvec(5,S); d0=degree(K,C,u); assert abs(d0)==(m-1)*(m-3)//8
    P=None
    if real:
        ts=[i-M//2 for i in range(M)]
        P=[[Fr(t**k) for k in range(1,5)]+[Fr(0)] for t in ts]
        c=[sum(p[k] for p in P)/M for k in range(4)]
        P+=[c+[Fr(1)],c+[Fr(-1)]]
        assert certify(P,[tuple(sorted(f)) for f in K],range(M+2)) is not None
    nv=M+2; inc=[]
    for h in(a,b):
        for(i1,i2) in pairs:
            tau=(i1,i2,h); w=nv; nv+=1
            C[w]=[-(x+y+z) for x,y,z in zip(C[i1],C[i2],C[h])]
            st=[f for f in K if set(tau)<=set(f)]; assert st
            if real:
                mid=[sum(P[t][k] for t in tau)/3 for k in range(5)]; cen=[sum(p[k] for p in P)/len(P) for k in range(5)]
                e=Fr(1,2)
                pl=[]
                for f in K:
                    A,B=plane([P[i] for i in f]); s=sg(sum(x*y for x,y in zip(A,cen))+B); pl.append((A,B,s,set(tau)<=set(f)))
                while True:
                    q=[x+e*(x-y) for x,y in zip(mid,cen)]
                    if all((sg(sum(x*y for x,y in zip(A,q))+B)==(-s if vis else s)) for A,B,s,vis in pl): break
                    e/=2
                P.append(q)
            K=[f for f in K if not set(tau)<=set(f)]+[tuple(w if z==t else z for z in f) for f in st for t in tau]
            nd=degree(K,C,u); inc.append(abs(nd)-abs(d0)); d0=nd
    assert closed_oriented(K)
    V=nv; assert V==m+3*n+2 and set().union(*K)==set(range(V))
    f=fvec(K,5); assert f[0]-f[1]+f[2]-f[3]+f[4]==2 and f[4]==2*f[1]-6*V+12
    exp=[(m-3)//2+k for _ in range(2) for k in range(n)]
    assert inc==exp,(inc,exp)
    ex=(m-1)*(m-3)//8+n*(m-3)+n*(n-1)
    d2=degree(K,C,rvec(5,S)); assert abs(d0)==ex==abs(d2)
    if real: assert certify(P,[tuple(sorted(f)) for f in K],range(V)) is not None
    return V,abs(d0),f
tot=0
for m in(5,7,9,11,13):
    for n in range(0,m+1):
        if m+3*n>30: continue
        for rep in range(3):
            S0=random.sample(range(m),n); real= m+3*n<=17 and rep==0
            V,d,f=build(m,n,real,S0); tot+=1
        print(m,n,'V',V,'d',d,'upper',(5*V*V-40*V+76)//16,'E',f[1],'F',f[4],'convex realisation' if m+3*n<=17 else '',flush=True)
print('total',tot)
