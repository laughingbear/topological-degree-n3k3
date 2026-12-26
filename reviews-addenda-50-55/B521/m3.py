# exact: M3 with planar B -> (PP). Members by exact functionals. B521
import random,itertools,time
from fractions import Fraction as Fr
from collections import Counter
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def null(rows,n):
    M=[list(map(Fr,r)) for r in rows]; piv=[];r=0
    for c in range(n):
        k=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; pv=M[r][c]; M[r]=[z/pv for z in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: M[i]=[a-M[i][c]*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    B=[]
    for c in range(n):
        if c not in piv:
            v=[Fr(0)]*n; v[c]=Fr(1)
            for i,pc in enumerate(piv): v[pc]=-M[i][c]
            B.append(v)
    return B
rng=random.Random(3); st=Counter(); t0=time.time()
while time.time()-t0<60:
    n=rng.choice([3,4]); r=lambda R:rng.randint(-R,R)
    P=[(r(9),r(9),r(9)) for _ in range(n)]; Pp=[(r(9),r(9),r(9)) for _ in range(n)]
    B=[(r(22),r(22),0) for _ in range(n+1)]
    S=[((i,j),tuple(a+b for a,b in zip(P[i],Pp[j]))) for i in range(n) for j in range(n)]
    allp=[('s',k,v) for k,v in S]+[('b',k,v) for k,v in enumerate(B)]
    # strict edges s-b by facets (generic only): edge iff two facets contain it; functional=sum of normals
    fac=[]
    for tr in itertools.combinations(allp,3):
        a,b,c=(x[2] for x in tr); nn=cross([x-y for x,y in zip(b,a)],[x-y for x,y in zip(c,a)])
        if nn==(0,0,0): continue
        s=[dot(nn,x[2])-dot(nn,a) for x in allp]
        if s.count(0)>3: continue
        if all(z>=0 for z in s): fac.append((tr,nn))
        elif all(z<=0 for z in s): fac.append((tr,tuple(-z for z in nn)))
    E={}
    for tr,nn in fac:
        for e in itertools.combinations(tr,2):
            if e[0][0]!=e[1][0]: E.setdefault((e[0][1],e[1][1]) ,[]).append(nn)
    mem=[(k,[a+b for a,b in zip(*v)]) for k,v in E.items() if len(v)==2]
    if not mem: continue
    st['conf']+=1
    for sg in (1,):
      for ek in (6,9,12):
        eps=Fr(1,10**ek)
        Cv=[(Fr(1),Fr(0),p[0]+1/eps,Fr(p[1]),Fr(p[2])) for p in P]; Bv=[(Fr(0),Fr(1),q[0]-1/eps,Fr(q[1]),Fr(q[2])) for q in Pp]
        Xv=[(Fr(1),1+eps*b[0],Fr(0),Fr(b[1]),Fr(0)) for b in B]
        assert all(x[1]>0 for x in Xv)
        # check the map really gives these vectors from (1,1+eps w1,w1,w2,0)
        for b,x in zip(B,Xv):
            o=(1,1+eps*b[0],b[0],b[1],0); assert (o[0],o[1],o[2]-(o[1]-o[0])/eps,o[3],o[4])==x
        allok=True; sgn=Counter()
        for ((i,j),b),eta in mem:
            m=-dot(eta,P[i]); m2=-dot(eta,Pp[j])
            # want y near (m,m2,eta) in old coordinates; in new coords the third dual coordinate is the same, y1,y2 change
            # solve in new coordinates: null space of the three vectors, choose element with eta-part closest: match two of eta coords
            N=null([Cv[i],Bv[j],Xv[b]],5); assert len(N)==2
            # match coordinates (eta2 ,eta3) or others
            ok=False
            for u,w in ((3,4),(2,4),(2,3)):
                d=N[0][u]*N[1][w]-N[0][w]*N[1][u]
                if d==0: continue
                al=(eta[u-2]*N[1][w]-eta[w-2]*N[1][u])/d; be=(N[0][u]*eta[w-2]-N[0][w]*eta[u-2])/d
                y=[al*a+be*b_ for a,b_ in zip(*N)]
                if all(dot(y,z)>0 for z in Cv[:i]+Cv[i+1:]+Bv[:j]+Bv[j+1:]+Xv[:b]+Xv[b+1:]):
                    ok=True
                    if y[4]!=0:
                        s=1 if y[4]>0 else -1; y=[z/abs(y[4]) for z in y]; sgn[s]+=1
                        # (PP) form
                        f=min(p[2]*y[2]+p[3]*y[3]+s*p[4] for p in Cv); g=min(q[2]*y[2]+q[3]*y[3]+s*q[4] for q in Bv)
                        F=[f+x[1]*g+x[3]*y[3] for x in Xv]
                        # x=(1,t,0,w2,0): 1*y1+t*y2+w2*eta2>=0 , y1=-f,y2=-g
                        FF=[f+x[1]*g-x[3]*y[3] for x in Xv]
                        assert FF[b]==0 and all(z<0 for k,z in enumerate(FF) if k!=b)
                    break
            if not ok: allok=False; break
        if allok: st['kept_all_members']+=len(mem); st['eps%d'%ek]+=1; break
    else: st['NOT kept']+=1
print(st)
