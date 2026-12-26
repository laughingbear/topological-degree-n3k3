# hole of corner v in S(V,V-9): exact gift wrapping at V=60, then limit-sign check of its rule; costs
import sympy as sp, numpy as np, sys
sys.argv=['x','A']
from itertools import combinations
from collections import Counter
from real import pts,setup
import lim
from lim import val,polyl,ray,quad,g,w
from comb import S
def det(M):
    M=[r[:] for r in M];n=len(M);s=1;pv=1
    for i in range(n-1):
        if M[i][i]==0:
            for r in range(i+1,n):
                if M[r][i]: M[i],M[r]=M[r],M[i];s=-s;break
            else: return 0
        for r in range(i+1,n):
            for c in range(i+1,n): M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//pv
        pv=M[i][i]
    return s*M[-1][-1]
def beta(L): 
    e=Counter(frozenset(x) for f in L for x in combinations(f,2)); return sum(1 for d in e.values() if d!=4)
def hole(V,p,v):
    D=10**14;P=[[int(round(x*D)) for x in r] for r in pts(V,p).tolist()]
    L=[frozenset((x+1)%V for x in f) for f in S(V,V-9)]
    keep=[f for f in L if v not in f]; O=[x for x in range(V) if x!=v]
    cnt=Counter(frozenset(t) for f in keep for t in combinations(f,3)); H=[]
    while True:
        op=[t for t,c in cnt.items() if c==1]
        if not op: break
        t=op[0]; opp=[f for f in keep+H if t<=f][0]-t; o=next(iter(opp)); T=[P[i] for i in sorted(t)]
        best=None
        for x in O:                       # tournament in the quotient by t: pick extreme w
            if x in t or x==o: continue
            if best is None: best=x;continue
            s=det(T+[P[best],P[x]]); s0=det(T+[P[best],P[o]])
            if (s>0)!=(s0>0): best=x
        f=t|{best}; F=[P[i] for i in sorted(f)]
        sg={det(F+[P[l]])>0 for l in O if l not in f}; assert len(sg)==1
        H.append(f)
        for z in combinations(f,3): cnt[frozenset(z)]+=1
        assert max(cnt.values())==2
    return L,keep,H
def rel(f,v,V): return tuple(sorted((x-v+V//2)%V-V//2 for x in f))
if __name__=="__main__":
    V=60;p=(0.26706,0.076228,-0.013551,-0.035097)
    G=14
    for v in(20,21):
        L,keep,H=hole(V,p,v); R=sorted(rel(f,v,V) for f in H); print('v parity',v%2,'hole',len(H),'cost',beta(L)-beta(keep+H))
        far=[f for f in R if f[0]<-G or f[3]>G]; loc=[f for f in R if f not in far]
        std=all((f[0]==-1 and f[1]==1 and f[3]==f[2]+1) or (f[2]==-1 and f[3]==1 and f[1]==f[0]+1) for f in far)
        print(' local',loc,'\n far all {-1,1,j,j+1}:',std,len(far),'j range',[f[2] if f[0]==-1 else f[0] for f in far])
        A=v%2; bad=[]
        # near ones (all with v taken as label A): every l except v; and v on the other side
        def ok(F):
            F=sorted(F); e=sp.sign(val(F)); 
            if e==0 or e*val(F+[A])>=0: return False
            for l in range(F[0]-60,F[-1]+61):
                if l not in F and l!=A and e*val(F+[l])<=0: return False
            for q in(0,1):
                P=e*polyl(F+[g],[x%2 for x in F]+[q]); r=F[-1]+59;r+=(r-q)%2;l=F[0]-59;l-=(l-q)%2
                if not(ray(P,g,r) and ray(P,g,l,-2)): return False
            return True
        print(' local ok',all(ok([x+A for x in f]) for f in loc))
        jn=[j for j in range(-G-2,G+2) if any(set(f)=={-1,1,j,j+1} for f in R)]
        # pair cluster {-1,1}: 2-det, 3-dets, v negative
        a,b=A-1,A+1;q0=1-A
        t=[val([a,b])>0,val([a,b,A])<0]+[val([a,b,l])>0 for l in range(-60,60) if l not in(a,b,A)]
        for q in(0,1): t+=[ray(polyl([a,b,g],[q0,q0,q]),g,58+q),ray(polyl([a,b,g],[q0,q0,q]),g,-58+q,-2)]
        print(' pair cluster',all(t))
        # all gaps j=A+d, d>=G  and j+1 = A-d (left side) : l right, left, middle ; l=v negative
        out=[]
        for side in(1,-1):
          for d0 in(G,G+1):
            if side==1: F=[a,b,A+g,A+g+1]; pj=(A+d0)%2; pr=[q0,q0,pj,1-pj]
            else: F=[A-g-1,A-g,a,b]; pj=(A-d0)%2; pr=[1-pj,pj,q0,q0]
            out.append(ray(polyl(F,pr),g,d0)); out.append(ray(-polyl(F+[A],pr+[A]),g,d0))
            for q in(0,1):
                R0,L0=(A+g+1,a) if side==1 else (b,A-g-1)
                pR=(1-pj) if side==1 else q0; pL=q0 if side==1 else 1-pj
                r=1+((pR+1-q)%2); out.append(quad(polyl(F+[R0+w],pr+[q]),d0,r))
                r=1+((pL-1-q)%2); out.append(quad(polyl(F+[L0-w],pr+[q]),d0,r))
                # middle: distance w>=2 from v, u>=1 from the pair; d=w+u
                w0=2+((A+2-q)%2); u0=1+((d0-w0-1)%2); N=8
                if side==1: K=[a,b,A+w+g,A+w+g+1,A+w]
                else: K=[A-w-g-1,A-w-g,a,b,A-w]
                P=polyl(K,pr+[q]); good=quad(P,u0+2*N,w0+2*N); PP=sp.Poly(P,g,w)
                for i in range(N):
                    uu=u0+2*i; good=good and ray(PP.eval(g,uu).as_expr(),w,max(w0,d0-uu))
                    ww=w0+2*i; good=good and ray(PP.eval(w,ww).as_expr(),g,max(u0,d0-ww))
                out.append(good)
        print(' far gaps',all(out),len(out),' near j with this shape',jn,flush=True)
    # local closure / cost independent of V: build list by the rule and test
