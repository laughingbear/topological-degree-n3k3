# Task 3(f): exact shapes with one flat group X (vectors in a 3-dim W of R^5), a=(1,a2,p), b=(b1,1,q), a2 and b1 both varying.
# Translate: view from v = x0+s*x1 (edge of conv X), drop x0,x1, hubs -> (0,0,1,t), heights; recheck every face.
from lib import *
import itertools, sympy as S, sys
R=lambda n,d:F(random.randint(-n,n),d)
def solve(M,b): 
    return [F(int(x.p),int(x.q)) for x in S.Matrix([[S.Rational(y.numerator,y.denominator) for y in r] for r in M]).LUsolve(S.Matrix([S.Rational(y.numerator,y.denominator) for y in b]))]
def faces(C,X,Z):
    out={}
    names=X+Z
    for x in X:
        for z,w in itertools.combinations(Z,2):
            y=[z3.Real('y%d'%i) for i in range(5)]; s=z3.Solver()
            for c in names: s.add(ldot(y,C[c])==0 if c in(x,z,w) else ldot(y,C[c])>0)
            if s.check()==z3.sat:
                m=s.model(); Y=[fr(m,u) for u in y]
                assert all((dot(Y,C[c])==0) if c in(x,z,w) else dot(Y,C[c])>0 for c in names)
                out[(x,z,w)]=Y
    return out
def lift(v4):   # paraboloid: last coordinate |v|^2/(v1+v2); all vectors extreme
    l=v4[0]+v4[1]; assert l>0
    return tuple(v4)+(sum(x*x for x in v4)/l,)
def make(seed,touch,nx=7,nz=6):
    random.seed(seed); C={}
    g0=(F(1,2)+R(2,8),)+(0,)*0; c1=g0[0]; g0=(c1,1-c1,R(4,8),R(4,8)); e=R(3,8); g1=(e,-e,F(1),R(4,8))
    X=[];Z=[]
    for i in range(nx):
        t=F(2*i-nx+1,8)+R(1,40); C['x%d'%i]=lift(tuple(g0[k]+t*g1[k] for k in range(4))); X.append('x%d'%i)
    # W=span(g0,g1,e5); a random linear form f vanishing on W (f5=0)
    N=S.Matrix([[S.Rational(u.numerator,u.denominator) for u in map(F,g)] for g in(g0,g1)]).nullspace()
    f=[F(int((N[0][k]*3+N[1][k]*2).p),int((N[0][k]*3+N[1][k]*2).q)) for k in range(4)]
    for kind in 'ab':
        i=0
        while i<nz:
            if kind=='a': v=(F(1),R(6,10),R(8,8),R(8,8))
            else: v=(R(6,10),F(1),R(8,8),R(8,8))
            if touch and dot(f,v)<=0: continue
            C[kind+str(i)]=lift(v); Z.append(kind+str(i)); i+=1
    return C,X,Z,f
def translate(C,X,Z,Y):
    """returns rays in R^4, heights, L functions"""
    # edge of conv X: consecutive extreme rays; found by LP
    for x0,x1 in itertools.combinations(X,2):
        y=[z3.Real('y%d'%i) for i in range(5)]; s=z3.Solver()
        for c in X: s.add(ldot(y,C[c])==0 if c in(x0,x1) else ldot(y,C[c])>0)
        if s.check()==z3.sat: break
    sg=F(random.randint(5,20),11)
    v=tuple(p+sg*q_ for p,q_ in zip(C[x0],C[x1]))
    assert all(dot(y_,v)>0 for y_ in Y.values())      # v is on the positive side of EVERY witness
    keep=[x for x in X if x not in(x0,x1)]
    m=keep[0]
    # basis: e1',e2' complement of W, e3'=C[m] , e4'=C[x1], e5'=v ; coordinates by solving
    for i,j in itertools.combinations(range(5),2):
        E=[tuple(F(int(k==i)) for k in range(5)),tuple(F(int(k==j)) for k in range(5)),C[m],C[x1],v]
        Mx=S.Matrix([[S.Rational(u.numerator,u.denominator) for u in map(F,r)] for r in E]).T
        if Mx.det()!=0: break
    inv=Mx.inv(); inv=[[F(int(x.p),int(x.q)) for x in inv.row(i)] for i in range(5)]
    D={}
    for c in keep+Z:
        w=[dot(r,C[c]) for r in inv]
        if c in keep:
            assert w[0]==0 and w[1]==0 and w[2]>0     # all kept hubs in ONE open half plane
            w=[u/w[2] for u in w]
        D[c]=w
    assert len(set(D[x][3] for x in keep))==len(keep)
    assert all((D[z][0],D[z][1])!=(0,0) for z in Z)
    rays={c:tuple(w[:4]) for c,w in D.items()}; H={c:w[4] for c,w in D.items()}
    fam=[]
    for T,y_ in Y.items():
        if T[0] not in keep: continue
        yy=[dot(y_,E[k]) for k in range(5)]; assert yy[4]>0
        l=[-u/yy[4] for u in yy[:4]]                 # height - l
        for c in D: 
            e=H[c]-dot(l,rays[c]); assert (e==0 if c in T else e>0)
        fam.append((T,l))
    return rays,H,fam,(x0,x1)
if __name__=='__main__':
    tot=dict(shapes=0,faces=0,kept=0,pairs=0,pairbad=0,ruleR=0,ruleRbad=0,AB=0)
    for seed in range(16):
        touch=seed%2==1
        C,X,Z,f=make(seed,touch); Y=faces(C,X,Z)
        side=[sum(dot(f,C[z][:4])>0 for z in Z),sum(dot(f,C[z][:4])<0 for z in Z)]
        rays,H,fam,ed=translate(C,X,Z,Y)
        tot['shapes']+=1;tot['faces']+=len(Y);tot['kept']+=len(fam); tot['AB']+=sum(T[1][0]!=T[2][0] for T in Y)
        for (T1,l1),(T2,l2) in itertools.combinations(fam,2):
            if len(set(T1)&set(T2))>1: continue
            d=[v-u for u,v in zip(l1,l2)]            # y1-y2 : negative on corners of 1 only
            t1,t2=rays[T1[0]][3],rays[T2[0]][3]
            ok=all((dot(d,rays[c])==0) if (c in T1 and c in T2) else ((dot(d,rays[c])<0) if c in T1 else dot(d,rays[c])>0) for c in set(T1)|set(T2))
            if t1!=t2: ok=ok and ((d[3]>0)==(t1<t2)) and min(t1,t2)<-d[2]/d[3]<max(t1,t2)
            tot['pairs']+=1; tot['pairbad']+=not ok
            for (S1,S2) in((T1,T2),(T2,T1)):
                t,h=rays[S1[0]][3],rays[S2[0]][3]
                if t==h: continue
                p,q_=rays[S1[1]],rays[S1[2]]
                if p[0]*q_[1]==p[1]*q_[0]: tot['parallel']=tot.get('parallel',0)+1; continue
                for r in S2[1:]:
                    if r in S1: continue
                    lm=lam(p[:2],q_[:2],rays[r][:2])
                    if min(lm)>0:
                        tot['ruleR']+=1; P0,P1=Phi(p,q_,rays[r],t),Phi(p,q_,rays[r],h)
                        tot['ruleRbad']+= not((max(P0,P1)>0) if h>t else (min(P0,P1)<0))
        a2=len(set(C[z][1] for z in Z if z[0]=='a')); b1=len(set(C[z][0] for z in Z if z[0]=='b'))
        print('seed',seed,'touch' if touch else 'inside','Z on the two sides of a hyperplane through W',side,'distinct a2,b1:',a2,b1,'distinct c3,c4 after:',len(set(rays[z][2] for z in Z)),len(set(rays[z][3] for z in Z)),'faces',len(Y),'kept',len(fam),flush=True)
    print(tot)
