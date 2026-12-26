# own exact checks, written from the text only (B351)
from fractions import Fraction as F
import sys,json,random
def load(fn):
    T=open(fn).read().split(); K,Q,R=map(int,T[:3]); v=[F(x) for x in T[3:]]
    P=[tuple(v[3*i:3*i+3]) for i in range(K)]; v=v[3*K:]
    q=[tuple(v[3*i:3*i+3]) for i in range(Q)]; v=v[3*Q:]
    X=[tuple(v[2*i:2*i+2]) for i in range(R)]; return P,q,X
def ev(p,v): return p[0]*v[0]+p[1]*v[1]+p[2]
def member(P,Q,X,k,j,x):
    """a point of S(p_k,q_j,x) or None"""
    p,q=P[k],Q[j]; t,h=X[x]
    a,b,c=(p[i]+t*q[i] for i in range(3)); c-=h
    # line a v1+b v2+c=0 ; a>0 in signs (+): v1=-(b v2+c)/a, parameter v2=s
    base=(-c/a,F(0)); d=(-b/a,F(1))
    lo=hi=None
    cons=[tuple(P[i][m]-p[m] for m in range(3)) for i in range(len(P)) if i!=k]
    cons+=[tuple(Q[i][m]-q[m] for m in range(3)) for i in range(len(Q)) if i!=j]
    for y in range(len(X)):
        if y!=x:
            ty,hy=X[y]; g=[-(p[m]+ty*q[m]) for m in range(3)]; g[2]+=hy; cons.append(tuple(g))
    for g in cons: # g(base+s d)>0
        A=g[0]*d[0]+g[1]*d[1]; B=ev(g,base)
        if A==0:
            if B<=0:return None
        elif A>0: lo=-B/A if lo is None else max(lo,-B/A)
        else: hi=-B/A if hi is None else min(hi,-B/A)
    if lo is not None and hi is not None and lo>=hi: return None
    s=(lo+hi)/2 if lo is not None and hi is not None else (lo+1 if lo is not None else (hi-1 if hi is not None else F(0)))
    return (base[0]+s*d[0],s)
def signs(P,Q,X): return all(p[0]>0 and p[1]>0 for p in P) and all(q[0]>0 and q[1]<0 for q in Q) and all(x[0]>0 for x in X)
def track(P,Q,X):
    K,R=len(P),len(X); assert len(Q)==K+R-1
    return {(k,x):member(P,Q,X,k,k+x,x) for k in range(K) for x in range(R)}
def swap(P,Q,X,pts):
    """3 p's: is there e with e.grad>0 on all pieces, all member points on one side of Z+Re ?"""
    p,r,s=P; A=[p[i]-r[i] for i in range(3)];B=[p[i]-s[i] for i in range(3)]
    D=A[0]*B[1]-A[1]*B[0]; Z=((-A[2]*B[1]+A[1]*B[2])/D,(-A[0]*B[2]+A[2]*B[0])/D)
    assert ev(p,Z)==ev(r,Z)==ev(s,Z)
    # e=(1,m), m in open interval (mlo,mhi)
    mlo=max(-p[0]/p[1] for p in P); mhi=min(-q[0]/q[1] for q in Q)
    res=[]
    for sg in (1,-1):
        lo,hi=mlo,mhi; ok=True   # sg*((v-Z)_2 - m (v-Z)_1)>0
        for v in pts:
            a,b=v[0]-Z[0],v[1]-Z[1]; A_=-sg*a;B_=sg*b
            if A_==0: ok&=B_>0
            elif A_>0: lo=max(lo,-B_/A_)
            else: hi=min(hi,-B_/A_)
        res.append(ok and lo<hi)
    n=[]
    for i in range(0,21):
        m=mlo+(mhi-mlo)*F(2*i+1,42); up=sum((v[1]-Z[1])-m*(v[0]-Z[0])>0 for v in pts); n.append(max(up,len(pts)-up))
    return res,max(n)
B='/home/claude/blitzC/'
for fn in ['h11-ruleout/TRACK33.txt']+['h10-build/p3/m34_%d.txt'%i for i in (1,2,5,11,12,13)]+['h10-build/p3/m43_%d.txt'%i for i in (1,2,5,11,12,13)]:
    C=load(B+fn); T=track(*C); miss=[(('p%d'%k),'q%d'%(k+x),'x%d'%x) for (k,x),v in T.items() if v is None]
    pts=[v for v in T.values() if v]
    print(fn,len(C[0]),'x',len(C[2]),'signs',signs(*C),'members',len(pts),'missing',miss, 'swap',swap(*C,pts) if len(C[0])==3 else '')
# dimension count: rank mod a prime of the parametrisation (PP)-data x GL5 x scales -> vectors
M=2**31-1
def rank(rows):
    rows=[r[:] for r in rows]; rk=0; n=len(rows[0])
    for c in range(n):
        pv=next((i for i in range(rk,len(rows)) if rows[i][c]%M),None)
        if pv is None: continue
        rows[rk],rows[pv]=rows[pv],rows[rk]; iv=pow(rows[rk][c],-1,M); rows[rk]=[x*iv%M for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]: f=rows[i][c]; rows[i]=[(x-f*y)%M for x,y in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def codim(K,Qn,R):
    r=lambda:random.randrange(1,M)
    vec=[([1,0,r(),r(),r()],[2,3,4]) for _ in range(K)]+[([0,1,r(),r(),r()],[2,3,4]) for _ in range(Qn)]+[([1,r(),0,0,r()],[1,4]) for _ in range(R)]
    G=[[r() for _ in range(5)] for _ in range(5)]; N=len(vec); rows=[]
    ap=lambda u:[sum(G[i][j]*u[j] for j in range(5))%M for i in range(5)]
    def row(n,w): z=[0]*(5*N); z[5*n:5*n+5]=w; return z
    for n,(u,fr) in enumerate(vec):
        rows.append(row(n,ap(u)))
        for j in fr: rows.append(row(n,[G[i][j] for i in range(5)]))
    for i in range(5):
        for j in range(5):
            z=[0]*(5*N)
            for n,(u,_) in enumerate(vec): z[5*n+i]=u[j]
            rows.append(z)
    return 5*N-rank(rows)
for K,R in ((3,3),(3,4),(4,3),(4,4),(3,5),(5,3),(5,5)):
    f=max(0,K-4)+max(0,K+R-1-4)+2*max(0,R-3)
    print('track',K,R,'equations by rank',codim(K,K+R-1,R),'formula',f)
