import sys,json,glob,random,pickle
from core import *
def interval(a,b,pt,dr,I):
    """constraint a.v+b>0 on v=pt+s*dr; I=(lo,hi)"""
    c=a[0]*dr[0]+a[1]*dr[1]; d=a[0]*pt[0]+a[1]*pt[1]+b; lo,hi=I
    if c==0: return I if d>0 else None
    z=-d/c
    if c>0: lo=z if lo is None else max(lo,z)
    else: hi=z if hi is None else min(hi,z)
    if lo is not None and hi is not None and lo>=hi: return None
    return (lo,hi)
def ismem(P,Q,X,i,j,k):
    p,q=P[i],Q[j];t,h=X[k]
    a=(p[0]+t*q[0],p[1]+t*q[1]);b=p[2]+t*q[2]-h; n=a[0]**2+a[1]**2
    if n==0: return False
    pt=(-b*a[0]/n,-b*a[1]/n);dr=(-a[1],a[0]);I=(None,None)
    cons=[((r[0]-p[0],r[1]-p[1]),r[2]-p[2]) for l,r in enumerate(P) if l!=i]+[((r[0]-q[0],r[1]-q[1]),r[2]-q[2]) for l,r in enumerate(Q) if l!=j]
    for l,(t2,h2) in enumerate(X):
        if l!=k: cons.append(((-(p[0]+t2*q[0]),-(p[1]+t2*q[1])),h2-p[2]-t2*q[2]))
    for a,b in cons:
        I=interval(a,b,pt,dr,I)
        if I is None: return False
    return True
def rays(P,Q,X): return [[p[0],p[1],-1,0] for p in P]+[[q[0],q[1],0,-1] for q in Q]+[[0,0,-1,-x[0]] for x in X]
def allmem(P,Q,X): return [(i,j,k) for i in range(len(P)) for j in range(len(Q)) for k in range(len(X)) if ismem(P,Q,X,i,j,k)]
def rnd_move(P,Q,X,eps,rn):
    m=lambda z:z*(1+eps*Fr(rn.randint(-10**6,10**6),10**6))
    return [[m(c) for c in p] for p in P],[[m(c) for c in q] for q in Q],[[m(c) for c in x] for x in X]
def track_signs(P,Q,X,mem,plus):
    """rule check; mem in local indices"""
    s=Track.__new__(Track); Track.__init__(s,len(P),len(X),(),plus) if len(Q)==len(P)+len(X)-1 else None
    K,nq=len(P),len(Q)
    s.mem=[(i,K+j,K+nq+k) for i,j,k in mem]; s.setup()
    val,bad=s.vals(rays(P,Q,X)); return s,val,bad
def check(s,val):
    pr=s.pair_all(); b=sum(all(val[abs(x)]*x<0 for x in c) for c in pr)
    _,cnt=s.broken(val); return len(pr),b,cnt
def load(fn):
    L=[l.split() for l in open(fn) if l.strip()]; a,b,c=map(int,L[0])
    L=[[Fr(z) for z in l] for l in L[1:]]; return L[:a],L[a:a+b],[l[:2] for l in L[a+b:a+b+c]]
def main():
    rn=random.Random(1)
    B='/home/claude/blitzC/'
    for fn in [B+'h11-ruleout/TRACK33.txt']+sorted(glob.glob(B+'h12-prover/out/s3*.txt'))+sorted(glob.glob(B+'h10-build/p3/m43_*.txt')):
        P,Q,X=load(fn);K,R=len(P),len(X); want=[(k,k+x,x) for k in range(K) for x in range(R)]
        if len(Q)!=K+R-1: print('skip',fn);continue
        have=[m for m in want if ismem(P,Q,X,*m)]
        eps=Fr(1,10**6)
        while True:
            P2,Q2,X2=rnd_move(P,Q,X,eps,rn); h2=[m for m in want if ismem(P2,Q2,X2,*m)]
            if set(have)<=set(h2): break
            eps/=100
        s,val,bad=track_signs(P2,Q2,X2,h2,'full'); r=check(s,val)
        extra=''
        if len(h2)<len(want):
            s,val,_=track_signs(P2,Q2,X2,want,'full'); extra=' ; with ALL %d claimed as members: pairs %s'%(len(want),check(s,val))
        print(fn.split('/')[-1],'members',len(have),'/',len(want),'moved',float(eps),len(h2),'bad signs',len(bad),'(pairs, broken pairs, broken triples)',r,extra,flush=True)
    d=json.load(open(B+'h11-ruleout/code/cert_diag_4_3.json'))
    P0=[[Fr(c) for c in p] for p in d['p']];Q0=[[Fr(c) for c in p] for p in d['q']];H=[[Fr(c) for c in p] for p in d['hubs (s,t,h)']]
    for sg in(1,-1):
        for hs in(1,-1):
            P=[[sg*c for c in p] for p in P0];Q=[[sg*c for c in p] for p in Q0];X=[[h[1]/h[0],hs*h[2]/h[0]] for h in H]
            mem=[m for m in map(tuple,d['family']) if ismem(P,Q,X,*m)]
            print('diag sign',sg,hs,'members',len(mem))
            if len(mem)==12:
                e=Fr(1,10**6)
                while True:
                    P2,Q2,X2=rnd_move(P,Q,X,e,rn)
                    if all(ismem(P2,Q2,X2,*m) for m in mem): break
                    e/=100
                s,val,bad=track_signs(P2,Q2,X2,mem,'free'); print('  diag 4x3: bad signs',bad[:3],check(s,val),'S broken',sum(all(val[abs(x)]*x<0 for x in c) for c in s.S_clauses()),flush=True)
main()
