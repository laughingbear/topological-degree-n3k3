import random,sys,time
from fractions import Fraction as Fr
from itertools import combinations as cb, product
from collections import Counter
seed=int(sys.argv[1]);LIM=float(sys.argv[2]);R=random.Random(seed);C=Counter();mx=Counter()
def d3(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
sg=lambda x:(x>0)-(x<0)
class Cfg: pass
def build(W,al,be):
    "W homogeneous plane points, rho>0 assumed; None if not general position"
    n=len(W);Qs={}
    for Q in cb(range(n),4):
        m=[(-1)**r*d3(*[W[q] for q in Q if q!=Q[r]]) for r in range(4)]
        if 0 in m:return None
        A=sum(x*al[q] for x,q in zip(m,Q));B=sum(x*be[q] for x,q in zip(m,Q))
        if B==0:return None
        Qs[Q]=(Fr(-A,B),dict(zip(Q,m)),A,B)
    ts=sorted((v[0],Q) for Q,v in Qs.items())
    if any(ts[i][0]==ts[i+1][0] for i in range(len(ts)-1)):return None
    o=Cfg();o.n=n;o.Q=Qs;o.ts=[t for t,_ in ts];o.fq=[Q for _,Q in ts];o.N=len(ts)+1
    o.idx={Q:i for i,(_,Q) in enumerate(ts)}
    full=(1<<o.N)-1;o.full=full;o.pos={}   # bitmask of time intervals where c is above plane(T)
    for Q,(t,m,A,B) in Qs.items():
        i=o.idx[Q];before=(1<<(i+1))-1
        for c in Q:
            T=tuple(q for q in Q if q!=c)
            aft=B*m[c]>0
            o.pos[T,c]=(full^before) if aft else before
    o.W=W;o.al=al;o.be=be;return o
def low(o,T,Rs):
    k=o.full;T=tuple(sorted(T))
    for c in Rs:
        if c not in T:k&=o.pos[T,c]
    return k
def seppts(kind):
    "plane points with (SEP), homogeneous (1,x,y)"
    M=10**6
    while 1:
        na,nx,nb=[R.choice([1,2,3,3,4]) for _ in 3*'a'] if kind!='big' else (3,3,3)
        if na+nx+nb<5: continue
        G=[]
        if kind in('rand','big'): # random, reject by exact SEP
            P=[(1,R.randint(-60,60),R.randint(-60,60)) for _ in range(na+nx+nb)]
            c=[(1,-40,-20),(1,0,50),(1,40,-20)];w=R.choice([20,40,60])
            for g,k in enumerate((na,nx,nb)):
                G.append([(1,c[g][1]+R.randint(-w,w),c[g][2]+R.randint(-w,w)) for _ in range(k)])
        elif kind=='tight': # groups fill three sectors of a point; gaps of size 1 in 10^3..10^6
            L=R.choice([1,2,50,10**4]);sgn=R.choice([1,-1]);G=[[],[],[]];mag=lambda:R.choice([1,2,R.randint(1,9),L+R.randint(0,3),R.randint(1,2*L+5),10**5+R.randint(0,99)])
            for g,k in enumerate((na,nx,nb)):
                for _ in range(20000):
                    x=R.choice([1,-1])*mag();y=R.choice([1,-1])*mag()
                    if R.random()<.5:
                        z=L+R.choice([1,-1])*mag();x,y=R.choice([(x,z-x),(z-y,y)])
                    l=[-sgn*x,-sgn*y,sgn*(x+y-L)]
                    if l[g]>0 and all(l[q]<0 for q in range(3) if q!=g) and (1,x,y) not in G[g]:G[g].append((1,x,y))
                    if len(G[g])==k:break
            if [len(g) for g in G]!=[na,nx,nb]:continue
        elif kind=='clust': # each group: tiny cluster plus maybe one far; or one group swallowing the middle
            cen=[(-1000,-500),(0,1000),(1000,-500)]
            for g,k in enumerate((na,nx,nb)):
                f=R.choice([5,30,600]);G.append([(1,cen[g][0]+R.randint(-f,f),cen[g][1]+R.randint(-f,f)) for _ in range(k)])
        if all(sepd(G[i],G[(i+1)%3]+G[(i+2)%3]) for i in range(3)):return G
def sepd(P,Q):
    "strict separation, exact: some line through two points (perturbed) - test by hull disjointness"
    # disjoint iff no point of one in hull(other) and no segments cross (closed)
    def ori(a,b,c):return sg(d3(a,b,c))
    def inn(p,S):
        for T in cb(S,3):
            s=[ori(p,T[0],T[1]),ori(p,T[1],T[2]),ori(p,T[2],T[0])]
            if not(1 in s and -1 in s):return True
        return p in S
    if any(inn(p,Q) for p in P) or any(inn(q,P) for q in Q):return False
    for a,b in cb(P,2):
        for c,d in cb(Q,2):
            if ori(a,b,c)*ori(a,b,d)<=0 and ori(c,d,a)*ori(c,d,b)<=0:return False
    return True
def bits(k):
    r=[];i=0
    while k:
        if k&1:r.append(i)
        k>>=1;i+=1
    return r
def isint(k): # bitmask contiguous
    if k==0:return True
    k//=k&-k;return k&(k+1)==0
def walk(o,A,X,B,S):
    "list of T_R per interval; count F1"
    Rs=list(S)+list(X);w=[None]*o.N;cov=[0]*o.N
    for a in A:
        if a in S:
            for b in B:
                if b in S:
                    for x in X:
                        for i in bits(low(o,(a,x,b),Rs)):cov[i]+=1;w[i]=(a,x,b)
    return w,cov
def analyse(o,A,X,B,om=True):
    al=A+X+B;AB=A+B;nS=len(AB)
    wf,cov=walk(o,A,X,B,AB)
    C['F1']+=o.N;C['F1bad']+=sum(c!=1 for c in cov)
    if any(c!=1 for c in cov):return
    # H sign masks for pair
    H={}
    for a in A:
        for b in B:
            for c in AB:
                if c in(a,b):continue
                k=0
                for x in X:
                    k|=low(o,(a,x,b),X)&o.pos[tuple(sorted((a,x,b))),c]
                H[a,b,c]=k;C['H']+=1
                ch=bin((k^(k>>1))&(o.full>>1)).count('1');C['Hbad']+=ch>2
                # the only zeros: flat times of {a,b,x,c} with x minimal there -> must be the sign changes
                z=0
                for x in X:
                    i=o.idx[tuple(sorted((a,b,c,x)))]
                    if len(X)==1 or low(o,(a,x,b),X)>>i&1:z|=1<<i  # x minimal on interval i (and at its end i, unless a kink with c - excluded)
                C['zeros']+=1;C['zerosbad']+=z!=((k^(k>>1))&(o.full>>1))
    # convexity by values
    if R.random()<.05:
        T=[o.ts[0]-1]+[(p+q)/2 for p,q in zip(o.ts,o.ts[1:])]+[o.ts[-1]+1]
        a,b=R.choice(A),R.choice(B)
        for c in AB:
            if c in(a,b):continue
            v=[]
            for i,t in enumerate(T):
                x=[x for x in X if low(o,(a,x,b),X)>>i&1];assert len(x)==1
                q=o.Q[tuple(sorted((a,b,c,x[0])))];v.append((q[2]+t*q[3])/q[1][c])
            u=sg(d3(o.W[a],o.W[b],o.W[c]))*sg(d3(o.W[a],o.W[b],o.W[X[0]]))
            sl=[(v[i+1]-v[i])/(T[i+1]-T[i]) for i in range(len(v)-1)]
            C['convex']+=1;C['convexbad']+=any((y-x)*u<0 for x,y in zip(sl,sl[1:]))
    # possible cells
    poss=[]
    for a in A:
        for b in B:
            oth=[c for c in AB if c not in(a,b)]
            ends={}
            for c in oth:
                k=H[a,b,c]
                for i in bits((k^(k>>1))&(o.full>>1)):
                    C['twoends']+=i in ends;ends[i]=c
            Lft=[(0,None)]+[(i+1,c) for i,c in ends.items()];Rg=[(o.N-1,None)]+[(i,c) for i,c in ends.items()]
            for l,c1 in Lft:
                for r,c2 in Rg:
                    if l>r:continue
                    m=((1<<(r+1))-1)^((1<<l)-1)
                    if any(c is not None and m&~H[a,b,c] for c in(c1,c2)):continue
                    d=frozenset(x for x in(a,b,c1,c2) if x is not None)
                    I=frozenset(c for c in oth if m&~H[a,b,c])
                    poss.append((a,b,l,r,d,I))
    a0=R.choice(A);b0=R.choice(B);rest=[c for c in AB if c not in(a0,b0)]
    if len(rest)>6: return
    cellsof={}
    fam=[];used=set();order=[]
    for i,T in enumerate(wf):
        if not order or order[-1][1]!=T:order.append((i,T))
    seen=set()
    L=order[:];R.shuffle(L)
    for i,(a,x,b) in L:
        if (a,x,b) in seen or a==a0 or b==b0:continue
        if {(a,x),(x,b),(a,b)}&used:continue
        used|={(a,x),(x,b),(a,b)};fam.append((i,(a,x,b)));seen.add((a,x,b))
    fam.sort();runs=[];last=None
    for i,T in fam:
        if T[1]!=last:runs.append(i);last=T[1]
    ES=Counter()
    p=Fr(1,R.choice([2,3,5,10]))
    oms=[lambda D:1,(lambda D,tj=(runs[0] if runs else 0):int(D[2]<=tj<=D[3]))]
    rw={D[:4]:R.choice([0,0,1,7]) for D in poss};oms.append(lambda D:rw[D[:4]])
    lhs=[Fr(0)]*3;rhs=[Fr(0)]*3
    for r in range(len(rest)+1):
        for s in cb(rest,r):
            S=set(s)|{a0,b0};w,cov=walk(o,A,X,B,S)
            C['F1S']+=o.N;bad=sum(c!=1 for c in cov);C['F1Sbad']+=bad
            if bad:continue
            # cells from the walk
            cells=[];l=0
            for i in range(1,o.N+1):
                if i==o.N or (w[i][0],w[i][2])!=(w[l][0],w[l][2]):
                    cells.append((w[l][0],w[l][2],l,i-1));l=i
            bd=2*len(S&set(A))*len(S&set(B));C['B']+=1;C['Bbad']+=len(cells)-1>bd;mx['B']=max(mx['B'],Fr(len(cells)-1,bd))
            pred={D[:4]:D for D in poss if (D[4]-{a0,b0})<=S and not D[5]&S}
            C['iff']+=1;C['iffbad']+=set(cells)!=set(pred) or len(cells)!=len(pred)
            pr=p**len(s)*(1-p)**(len(rest)-len(s));p2=p/2;pr2=p2**len(s)*(1-p2)**(len(rest)-len(s))
            for D in pred.values():
                for j in range(3):
                    lhs[j]+=pr*len(D[5])*oms[j](D);rhs[j]+=pr2*oms[j](D)
            # events of Lemma B: birth/death mechanism; Lemma A
            RR=list(S)+X
            for i in range(o.N-1):
                if w[i]!=w[i+1]:
                    q=o.fq[i];C['flip%d'%(sorted([sum(m>0 for m in o.Q[q][1].values())])[0]%2)]+=1
                    C['flipbad']+=not(set(w[i])|set(w[i+1])==set(q))
                    if (w[i][0],w[i][2])!=(w[i+1][0],w[i+1][2]):
                        e1=(w[i][0],w[i][2]);e2=(w[i+1][0],w[i+1][2])
                        g=lambda e,i:any(low(o,(e[0],e[1],z),RR)>>i&1 for z in RR if z not in e)
                        C['bd']+=1;C['bdbad']+=not(not g(e1,i+1) or not g(e2,i))
            for i in range(o.N):
                if w[i]!=wf[i]:
                    C['A']+=1;a,x,b=wf[i];T=tuple(sorted(w[i]))
                    C['Abad']+=not any(c not in T and not o.pos[T,c]>>i&1 for c in(a,b))
            # block inequality
            loc=lambda i:next(D for D in pred.values() if D[2]<=i<=D[3])
            if set(cells)==set(pred):
                k2=sum(w[i]!=T for i,T in fam);bdv=sum(len(loc(i)[5]) for i in runs)+sum(len(D[5]) for D in pred.values())
                C['blk']+=1;C['blkbad']+=k2>bdv
                for i,T in fam:
                    if w[i]!=T:C['cI']+=1;C['cIbad']+=not(({T[0],T[2]}&loc(i)[5]))
    for j in range(3):
        C['CS']+=1;C['CSbad']+=lhs[j]>16/p*rhs[j]
        if rhs[j]:mx['CS']=max(mx['CS'],lhs[j]/(16/p*rhs[j]))
def F2(o,ids):
    for S in (ids,[c for c in ids if R.random()<.8]):
        if len(S)<4:continue
        L={T:low(o,T,S) for T in cb(sorted(S),3)}
        for u,v in cb(sorted(S),2):
            k=0
            for z in S:
                if z!=u and z!=v:k|=L[tuple(sorted((u,v,z)))]
            C['F2']+=1;C['F2bad']+=not isint(k)
def null2(M):
    M=[[Fr(x) for x in r] for r in M];pv=[];r=0
    for c in range(5):
        k=next((i for i in range(r,3) if M[i][c]!=0),None)
        if k is None:continue
        M[r],M[k]=M[k],M[r];M[r]=[x/M[r][c] for x in M[r]]
        for i in range(3):
            if i!=r:M[i]=[x-M[i][c]*y for x,y in zip(M[i],M[r])]
        pv.append(c);r+=1
        if r==3:break
    if r<3:return None
    out=[]
    for f in [c for c in range(5) if c not in pv]:
        v=[Fr(0)]*5;v[f]=Fr(1)
        for i,c in enumerate(pv):v[c]=-M[i][f]
        out.append(v)
    return out
def direct(V,A,X,B):
    mem=set()
    for a,x,b in product(A,X,B):
        N=null2([V[a],V[x],V[b]]);assert N
        g=[tuple(sum(p*q for p,q in zip(f,V[c])) for f in N) for c in range(len(V)) if c not in(a,x,b)]
        if (0,0) in g:continue
        for r in g:
            if all((k:=r[0]*c[1]-r[1]*c[0])>0 or (k==0 and r[0]*c[0]+r[1]*c[1]>0) for c in g):mem.add((a,x,b));break
    return mem
def r5():
    na,nx,nb=[R.choice([1,2,3,3]) for _ in 'abc'];
    if na+nx+nb<5:return
    v=[R.randint(-3,3),R.randint(-3,3),1,R.randint(-3,3),R.randint(-3,3)];D=R.choice([1,4,100])
    sc=lambda:R.choice([Fr(R.randint(-9,9),4),Fr(R.randint(-900,900),301)])
    while 1:
        zz=R.choice([Fr(1,4),Fr(1,2),1]);s0=sc;sg2=R.choice([1,-1])
        G=[[(Fr(1),zz*sc()) for _ in range(na)],[(sc(),sc()) for _ in range(nx)],[(zz*sc(),Fr(1)) for _ in range(nb)]]
        de=lambda p,q:p[0]*q[1]-p[1]*q[0]
        # x rejection one by one
        if not all(de(a,b)>0 for a in G[0] for b in G[2]):continue
        X=[]
        for _ in range(300):
            x=(sc(),sc())
            if all(de(a,x)>0 for a in G[0]) and all(de(x,b)>0 for b in G[2]):X.append(x)
            if len(X)==nx:break
        if len(X)==nx:G[1]=X;break
    V=[]
    for g,s in zip(G,(1,-1,1)):
        for z in g:
            while 1:
                y=list(z)+[Fr(R.randint(-120,120),D if D<9 else 6) for _ in 'pqr']
                if s*sum(p*q for p,q in zip(v,y))>0:V.append(y);break
    A=list(range(na));X=list(range(na,na+nx));B=list(range(na+nx,len(V)))
    W=[(y[0],y[1],sum(p*q for p,q in zip(v,y))) for y in V]
    al=[2*y[3]+y[4] for y in V];be=[y[3]+y[4] for y in V]
    if any(d3(W[a],W[x],W[b])==0 for a in A for x in X for b in B):C['r5deg']+=1
    o1=build(W,al,be)
    if not o1:C['r5notgen']+=1;return
    o2=build(W,[-x for x in al],[-x for x in be]);S=set()
    for o in(o1,o2):
        w,c=walk(o,A,X,B,A+B);C['F1']+=o.N;C['F1bad']+=sum(k!=1 for k in c);S|=set(w)
    d=direct(V,A,X,B);C['R5cfg']+=1;C['R5mem']+=len(d);C['R5bad']+=d!=S
    F2(o1,range(len(V)));analyse(o1,A,X,B)
def run(G,ctrl=False):
    W=sum(G,[]);n=len(W);na,nx=len(G[0]),len(G[1]);h=R.choice([5,1000,10**5])
    f=R.choice([0,1]);r2=lambda:R.randint(-h,h)
    al=[r2()+f*(p[1]**2+p[2]**2)//50 for p in W];be=[r2() for p in W]
    o=build(W,al,be)
    if not o:C['notgen']+=1;return
    A=list(range(na));X=list(range(na,na+nx));B=list(range(na+nx,n))
    if ctrl:
        w,c=walk(o,A,X,B,A+B);C['ctrlF1']+=o.N;C['ctrlF1fail']+=sum(k!=1 for k in c);mx['ctrl']=max(mx['ctrl'],max(c));C['ctrl_zero']+=c.count(0);return
    C['cfg']+=1;F2(o,range(n));analyse(o,A,X,B)
    # control Lemma A with X not kept whole
    if nx>1:
        wf,_=walk(o,A,X,B,A+B);w,_=walk(o,A,X[1:],B,A+B)
        for i in range(o.N):
            if w[i]!=wf[i]:
                T=tuple(sorted(w[i]));C['ctrlA']+=1;C['ctrlAfail']+=not any(c not in T and not o.pos[T,c]>>i&1 for c in(wf[i][0],wf[i][2]))
t0=time.time();j=0
while time.time()-t0<LIM:
    j+=1;k=j%5
    if k==0:r5()
    elif k==4:run([[(1,R.randint(-60,60),R.randint(-60,60)) for _ in range(3)] for _ in 'abc'],True)
    else:
        kk=['','rand','tight','clust'][k];C[kk]+=1;run(seppts(kk))
print(sorted(C.items()),{k:float(v) for k,v in mx.items()})
