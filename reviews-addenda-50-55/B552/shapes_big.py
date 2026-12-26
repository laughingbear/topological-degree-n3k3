# real convex 4-polytopes with one flat group. All decisions in exact integers/Fractions (floats only propose facets).
import random,sys,time
from fractions import Fraction as Fr
from itertools import combinations
import numpy as np
from scipy.spatial import ConvexHull
import sympy
def det(M):
    M=[r[:] for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
def rank(vs): return sympy.Matrix(vs).rank()
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def faces(pts):
    V=[(1,)+tuple(p) for p in pts]; F=set()
    try: H=ConvexHull(np.array(pts,float))
    except Exception: return None
    for sx in H.simplices:
        R=[list(V[i]) for i in sx]
        y=[(-1)**k*det([[r[j] for j in range(5) if j!=k] for r in R]) for k in range(5)]
        if not any(y): continue
        v=[dot(y,c) for c in V]
        if min(v)<0 and max(v)>0: continue      # not a true facet: thrown away
        if max(v)<=0: y=[-t for t in y]
        g=0
        for t in y: g=np.gcd(g,abs(t)) if abs(t)<2**62 else 1
        F.add(tuple(int(t) for t in y))
    # facets as (functional, zero set)
    fac=[(y,frozenset(i for i,c in enumerate(V) if dot(y,c)==0)) for y in F]
    tri={}
    for y,z in fac:
        for t in combinations(sorted(z),3):
            if t in tri: continue
            S=[g for g,zz in fac if set(t)<=zz]
            Y=[sum(c) for c in zip(*S)]
            if all(dot(Y,c)>0 for i,c in enumerate(V) if i not in t) and all(dot(Y,V[i])==0 for i in t): tri[t]=Y
    return V,tri,fac
def circ_pt(rng,R): 
    a,b=rng.randint(-40,40),rng.randint(1,40); d=a*a+b*b
    s=rng.choice((-1,1)); return round(R*s*(a*a-b*b)/d),round(R*2*a*b/d)
def shape(kind,rng):
    m,k=rng.randint(14,24),rng.randint(5,8); R=1000; X=set(); Y=set()
    while len(X)<m: X.add(circ_pt(rng,R)+(0,0))
    while len(Y)<k:
        if kind=='cut':  # E cuts the shape
            a=circ_pt(rng,R); Y.add((rng.randint(-150,150),rng.randint(-150,150))+a)
        elif kind=='touch': # E a supporting plane: two inequalities x3>=0,x4>=0
            Y.add((rng.randint(-900,900),rng.randint(-900,900),rng.randint(1,900),rng.randint(1,900)))
        elif kind=='sphere':
            v=[rng.gauss(0,1) for _ in range(4)]; n=sum(t*t for t in v)**.5; Y.add(tuple(round(R*t/n) for t in v))
        elif kind=='opp':  # many pairs of corners opposite with respect to a point of the edge x0x1 is made in test
            a=circ_pt(rng,R); Y.add((0,0)+a); Y.add((0,0,-a[0],-a[1]))
    return sorted(X)+sorted(Y)
stat=dict(shapes=0,members=0,two=0,pairs=0,triples=0,R2=0,R2both=0,Nq=0,Vq=0,opp=0,nonsimp=0,mixed=0,N_live=0,N_between=0,V_live=0)
def test(pts,rng):
    r=faces(pts)
    if r is None: return
    V,tri,fac=r; stat['shapes']+=1; stat['nonsimp']+=any(len(z)>4 for _,z in fac)
    # corners of the shape: rank of facets there; X = corners in W={c3=c4=0} (plane E: x3=x4=0)
    corner=[i for i in range(len(V)) if rank([y for y,z in fac if i in z] or [[0]*5])==4]
    X=[i for i in corner if V[i][3]==V[i][4]==0]
    if len(X)<3: return
    T0=[(t,y) for t,y in tri.items() if any(i in X for i in t)]
    two=[t for t,y in T0 if sum(i in X for i in t)>=2]
    ed=[tuple(i for i in t if i in X) for t in two]
    # edges of conv X
    def is_edge(a,b):
        s=[det([[V[i][j] for j in (0,1,2)] for i in (a,b,c)]) for c in X if c not in(a,b)]
        return all(x>0 for x in s) or all(x<0 for x in s)
    E=[(a,b) for a,b in combinations(X,2) if is_edge(a,b)]
    assert len(E)==len(X)
    for e in ed: assert all(p in E for p in combinations(e,2)) and (len(e)==2 or len(X)==3)
    stat['two']+=len(two)
    a,b=rng.choice(E)
    # s general: hubs get different directions; try s, exact test
    while True:
        s=Fr(rng.randint(1,50),rng.randint(1,50)) if not hasattr(rng,'fix') else rng.fix
        v=[V[a][i]+s*V[b][i] for i in range(5)]
        # basis of W/v: functional l with l(x0)=l(x1)=0, >0 on X; and tau from a second functional m with m(v)=0, m(x0)!=0
        l=[V[a][1]*V[b][2]-V[a][2]*V[b][1], V[a][2]*V[b][0]-V[a][0]*V[b][2], V[a][0]*V[b][1]-V[a][1]*V[b][0]]
        L=lambda c:l[0]*c[0]+l[1]*c[1]+l[2]*c[2]
        sg=[L(V[c]) for c in X if c not in(a,b)]
        if all(t<0 for t in sg): l=[-t for t in l]
        assert all(L(V[c])>0 for c in X if c not in (a,b))
        # m: any functional on W vanishing at v, independent of l
        for cand in ([v[1],-v[0],0],[v[2],0,-v[0]],[0,v[2],-v[1]]):
            if sympy.Matrix([l,cand]).rank()==2: break
        M=lambda c:cand[0]*c[0]+cand[1]*c[1]+cand[2]*c[2]
        tau={c:Fr(M(V[c]))/L(V[c]) for c in X if c not in(a,b)}
        if len(set(tau.values()))==len(tau): break
    # image in R^4: (c1,c2,c3,c4)=(x3,x4,L,M); hubs -> L*(0,0,1,tau)
    img={i:(Fr(V[i][3]),Fr(V[i][4]),Fr(L(V[i])),Fr(M(V[i]))) for i in range(len(V))}
    mem=[]
    for t,y in T0:
        h=[i for i in t if i in X]
        yv=dot(y,v)
        if len(h)==1: assert yv>0
        if len(h)!=1 or h[0] in(a,b): continue
        o=[i for i in t if i not in X]
        assert all(img[i][:2]!=(0,0) for i in o)
        assert rank([list(img[i]) for i in t])==3
        mem.append((tau[h[0]],h[0],frozenset(o),[Fr(c)/yv for c in y]))
    mem.sort(key=lambda m:m[0]); stat['members']+=len(mem)
    # d as a functional on R^4 through a section: signs from R^5 (d(v)=0 checked)
    def D(m,n): return [p-q for p,q in zip(m[3],n[3])]
    for m,n in combinations(mem,2):
        d=D(m,n); assert dot(d,v)==0
        for c in range(len(V)):
            if c not in corner: continue
            im,inn=(c==m[1] or c in m[2]),(c==n[1] or c in n[2]); x=dot(d,V[c])
            if im and inn: assert x==0
            elif im: assert x<0
            elif inn: assert x>0
        if m[0]<n[0]:
            # order in time: on W, d = x*M - chi*L with x>0
            sol=sympy.Matrix([[cand[k],-l[k]] for k in range(3)]).gauss_jordan_solve(sympy.Matrix(d[:3]))[0]
            assert sol[0]>0 and m[0]<Fr(str(sol[1]/sol[0]))<n[0]
        stat['pairs']+=1
    # Rule R, R2, N, V'' on ALL triangular faces at the group (edges may be shared; every used corner is strict)
    H={}
    for m in mem:
        for c in m[2]: H.setdefault(c,set()).add(m[0])
    cor=sorted(H); u={c:img[c][:2] for c in cor}; cr=lambda p,q:p[0]*q[1]-p[1]*q[0]
    stat['opp']+=sum(cr(u[p],u[q])==0 for p,q in combinations(cor,2))
    Phi={}
    def phi(p,q,r):
        if (p,q,r) not in Phi:
            D0=cr(u[p],u[q]); la=cr(u[r],u[q])/D0; mu=cr(u[p],u[r])/D0
            f=lambda c:(img[c][2],img[c][3])
            Phi[p,q,r]=None if la<=0 or mu<=0 else (la*f(p)[0]+mu*f(q)[0]-f(r)[0], -(la*f(p)[1]+mu*f(q)[1]-f(r)[1]))
        return Phi[p,q,r]
    tm={}
    for m in mem:
        p,q=sorted(m[2]); tm.setdefault((p,q),set()).add(m[0]); tm.setdefault((q,p),set()).add(m[0])
        if cr(u[p],u[q])==0: continue
        for r in cor:
            if r in(p,q): continue
            f=phi(p,q,r)
            if f is None: continue
            be=[h for h in H[r] if h<m[0]]; af=[h for h in H[r] if h>m[0]]; stat['R2']+=len(be)+len(af)
            g=lambda t:f[0]*t+f[1]
            for h in af: assert g(m[0])>0 or g(h)>0      # affine > 0 somewhere inside
            for h in be: assert g(m[0])<0 or g(h)<0
            if be and af:
                stat['R2both']+=1; assert f[0]>0 and all(g(h)>0 for h in af) and all(g(h)<0 for h in be)
    # patterns p,p',q',q in this order inside a half plane
    for (p,q),es in tm.items():
        if cr(u[p],u[q])<=0: continue
        ins=[r for r in cor if r not in(p,q) and cr(u[p],u[r])>0 and cr(u[r],u[q])>0]
        for P in ins:
            for Q in ins:
                if P==Q or cr(u[P],u[Q])<=0 or (P,q) not in tm or (p,Q) not in tm: continue
                for e in es:
                    for A in tm[P,q]:
                        for B in tm[p,Q]:
                            if len({e,A,B})<3: continue
                            lo=lambda S,t:any(h<t for h in S); hi=lambda S,t:any(h>t for h in S)
                            stat['Nq']+=1
                            bothP=all(lo(H[P],t) and hi(H[P],t) for t in(e,B)); bothQ=all(lo(H[Q],t) and hi(H[Q],t) for t in(e,A))
                            if bothP and bothQ:
                                stat['N_live']+=1; stat['N_between']+=min(A,B)<e<max(A,B)
                                if e<min(A,B): assert not(any(e<h<min(A,B) for h in H[P]) and any(e<h<min(A,B) for h in H[Q]))
                                if e>max(A,B): assert not(any(e>h>max(A,B) for h in H[P]) and any(e>h>max(A,B) for h in H[Q]))
                            for O in tm.get((P,Q),()):
                                # no circle: a (h) exists -> forbidden; second corner of the member of a must not be q' (h: p')
                                aP=[m[0] for m in mem if P in m[2] and Q not in m[2] and q not in m[2] and p not in m[2]]
                                aQ=[m[0] for m in mem if Q in m[2] and P not in m[2] and p not in m[2] and q not in m[2]]
                                stat['Vq']+=1
                                stat['V_live']+=(A<O<e<B or B<e<O<A or A<e<O<B or B<O<e<A)
                                if A<O<e<B: assert not any(e<x<B for x in aP)
                                if B<e<O<A: assert not any(B<x<e for x in aP)
                                if A<e<O<B: assert not any(A<x<e for x in aQ)
                                if B<O<e<A: assert not any(e<x<A for x in aQ)
if __name__=='__main__':
    seed=int(sys.argv[1]); lim=float(sys.argv[2]); rng=random.Random(seed); t=time.time(); k=0
    kinds=['cut','touch','sphere','opp']; per={x:0 for x in kinds}
    while time.time()-t<lim:
        kd=kinds[k%4]; k+=1; per[kd]+=1
        test(shape(kd,rng),rng)
    print('no assertion failed',per,stat)
