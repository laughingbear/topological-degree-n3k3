from base import *
from fractions import Fraction as F
import sys, random
for m in range(2,int(sys.argv[1])+1):
    N,X,T0,T1,tk,mem,sq,B=Kst(m); S0=faces(T0); S1=faces(T1)
    assert len(X)==5*m+4==sum(len(s)==1 for s in S1)
    for S in (S0,S1):
        assert all(is_sphere2(link(S,v)) for v in X) and betti2(S)==(1,0,0,1)
    assert {s for s in S0-S1 if len(s)<4}==set(tk)
    # 1.1 gluing order
    for k,Bk in enumerate(B):
        old=set(); vol=faces([sq[x] for x in Bk])
        i0=min(i for i,_ in Bk)
        for (i,j) in sorted(Bk,key=lambda x:(x[0], x[0]>i0 and x[1]<max(1,4*k+1-x[0]), x[1])):
            fs=faces([sq[i,j]]); inter=fs&old; j0=max(1,4*k+1-i)
            ai,ai1,p,q=('a',i),('a',i+1),('b',j),('b',j+1)
            if i>i0: want={(ai,p,q)} if j==j0 else {(ai,p,q),(ai,ai1,p)} if j>j0 else {(ai,ai1,q)}
            else: want={(ai,ai1,p)}
            if old: assert inter==faces(want),(m,k,i,j)
            old|=fs
        cnt={}
        for x in Bk:
            for f in combinations(sorted(sq[x]),3): cnt[f]=cnt.get(f,0)+1
        bs=faces([f for f in cnt if cnt[f]==1])
        assert is_sphere2(bs) and all(s in bs for s in vol if len(s)==1 or (len(s)==2 and s[0][0]==s[1][0]))
    # 1.3
    for i in range(1,N+1):
        for j in range(1,N+1):
            e=(('a',i),('b',j)) in S0
            assert e==((i in(1,N)) or (j in (1,N)) or (i+j)%4 in (0,1))
        for k in range(m+1):
            e=(('a',i),('c',k)) in S0
            assert e==((i-3<=4*k<=i+2*m) if i<=2*m else N-3<=4*k)
            assert e==((('b',i),('c',k)) in S0)
    # members
    assert len(mem)==m*m and all(t in S1 for t in mem)
    ed=[e for t in mem for e in combinations(t,2)]; assert len(ed)==len(set(ed))
    # pencil
    A=X[:N];Bb=X[N:2*N];C=X[2*N:-1];o=X[-1]
    subs=[c for r in range(len(C)+1) for c in combinations(C,r)]
    for cI in subs:
        assert contr(ind(S1,A+list(cI))) and contr(ind(S1,Bb+list(cI)))
    for i in range(N+1):
        assert contr(ind(S1,C+A[:i])) and contr(ind(S1,C+Bb[N-i:]))
    assert contr(ind(S1,C+Bb+[o]))
    # (3) cycle
    g=lambda v:{'a':0,'b':1,'c':2,'o':1}[v[0]]
    tri=[s for s in S1 if len(s)==3 and len({g(v) for v in s})==3]
    E=[]
    for t in S1:
        if len(t)==4 and len({g(v) for v in t})==3:
            fs=[f for f in combinations(t,3) if len({g(v) for v in f})==3]; assert len(fs)==2; E.append(tuple(fs))
    assert is_circle(E) and len(E)==len(tri)
    assert set(mem)<=set(tri)
    # bent rank 3 system, all splits
    n=0
    ok=False
    for e in (F(1,10**6),F(1,10**9)):
        P=[]
        for v in X:
            i=v[1]
            P.append({'a':(F(i),1-e*i*i,F(1)),'b':(F(i),-1+e*i*i,F(1)),'c':(2*i+F(3,4),e*i*i,F(1)),'o':(F(1),e*e,F(0))}[v[0]])
        L=10**20
        P=[tuple(int(x*L) for x in p) for p in P]
        spl=set()
        for x,y in combinations(range(len(X)),2):
            p,q=P[x],P[y]; w=(p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0])
            s=[sum(a*b for a,b in zip(w,r)) for r in P]
            assert sum(z==0 for z in s)==2
            base=frozenset(i for i,z in enumerate(s) if z>0)
            for ex in ((),(x,),(y,),(x,y)):
                W=base|set(ex)
                for U in (W,frozenset(range(len(X)))-W):
                    if 0<len(U)<len(X): spl.add(frozenset(U))
        assert len(spl)==len(X)*(len(X)-1),len(spl)
        full=0
        for W in spl:
            WW=[X[i] for i in W]
            assert contr(ind(S1,WW))
            Ws=set(WW)
            if all(0<sum(v in Ws for v in t)<3 for t in mem): full+=1
        assert full
    print('m',m,'V',len(X),'OK splits',len(spl),'cycle',len(E),'cuts through all members',full,stat,flush=True)
