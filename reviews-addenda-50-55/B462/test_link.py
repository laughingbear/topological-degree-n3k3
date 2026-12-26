# B462 exact test of the link M3 (B flat) -> (PP). Fractions only. usage: python3 test_link.py [seed]
import random, sys, math
from fractions import Fraction as Fr
from collections import Counter
rnd = random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
sub=lambda a,b:tuple(x-y for x,y in zip(a,b)); add=lambda a,b:tuple(x+y for x,y in zip(a,b))
def m3_members(P,Pp,B):
    """all (i,j,k): [P_i+Pp_j , B_k] is an edge of conv((P+P') u B) (geometric). second set: strict ones (only these two labels on the edge)."""
    S=[(add(p,q),('s',i,j)) for i,p in enumerate(P) for j,q in enumerate(Pp)]
    H=[(b,('h',k)) for k,b in enumerate(B)]; allp=S+H
    geo=set(); strict=set()
    for c,(_,i,j) in S:
        for b,(_,k) in H:
            d=sub(b,c)
            if d==(0,0,0): continue
            m=max(range(3),key=lambda r:abs(d[r])); r1,r2=[r for r in range(3) if r!=m]
            U=[];ok=True;extra=0
            for z,lab in allp:
                e=sub(z,c); u=(e[r1]*d[m]-e[m]*d[r1], e[r2]*d[m]-e[m]*d[r2])
                if u==(0,0):
                    if not 0<=e[m]*d[m]<=d[m]*d[m]: ok=False;break
                    if lab not in(('s',i,j),('h',k)): extra+=1
                else: U.append(u)
            if not ok or not halfplane(U): continue
            geo.add((i,j,k))
            if not extra: strict.add((i,j,k))
    return geo,strict
def halfplane(U):
    """are all nonzero plane vectors in one open half-plane?"""
    if not U: return True
    lo=hi=U[0]; cr=lambda a,b:a[0]*b[1]-a[1]*b[0]; dt=lambda a,b:a[0]*b[0]+a[1]*b[1]
    for u in U[1:]:
        a=cr(lo,u); b=cr(u,hi)
        inside = (a>0 and b>0) or (a==0 and dt(lo,u)>0) or (b==0 and dt(hi,u)>0)
        if cr(lo,hi)==0 and dt(lo,hi)>0: inside = a==0 and dt(lo,u)>0
        if inside: continue
        # extend: new cone must have angle < pi
        if a<0 and cr(u,hi)>0: lo=u
        elif b<0 and cr(lo,u)>0: hi=u
        else: return False
    return True
def pp_member(p,q,k,Pt,Qt,X):
    """definition of (PP) only. p,q affine (a,b,c); X list (t,h). True iff there is v."""
    a,b,c=Pt[p]; a2,b2,c2=Qt[q]; t,h=X[k]
    assert t>0
    G=(a+t*a2,b+t*b2,c+t*c2-h)
    ineq=[tuple(x-y for x,y in zip(o,Pt[p])) for i,o in enumerate(Pt) if i!=p]
    ineq+=[tuple(x-y for x,y in zip(o,Qt[q])) for i,o in enumerate(Qt) if i!=q]
    ineq+=[(-(a+s*a2),-(b+s*b2),-(c+s*c2-g)) for i,(s,g) in enumerate(X) if i!=k]
    if G[0]==0 and G[1]==0: return None
    n=G[0]**2+G[1]**2; v0=(-G[2]*G[0]/n,-G[2]*G[1]/n); d=(-G[1],G[0])
    lo=None;hi=None
    for A in ineq:
        k0=A[0]*v0[0]+A[1]*v0[1]+A[2]; k1=A[0]*d[0]+A[1]*d[1]
        if k1==0:
            if k0<=0: return False
        else:
            r=-k0/k1
            if k1>0: lo=r if lo is None or r>lo else lo
            else: hi=r if hi is None or r<hi else hi
    if lo is not None and hi is not None and lo>=hi: return False
    # independent check at an explicit point
    s=(lo+hi)/2 if lo is not None and hi is not None else (lo+1 if lo is not None else (hi-1 if hi is not None else Fr(0)))
    v=(v0[0]+s*d[0],v0[1]+s*d[1]); ev=lambda f:f[0]*v[0]+f[1]*v[1]+f[2]
    fv=sorted(map(ev,Pt)); gv=sorted(map(ev,Qt))
    assert ev(Pt[p])==fv[0] and (len(fv)<2 or fv[1]>fv[0]) and ev(Qt[q])==gv[0] and (len(gv)<2 or gv[1]>gv[0])
    F=[fv[0]+tt*gv[0]-hh for tt,hh in X]; assert F[k]==0 and all(F[i]<0 for i in range(len(X)) if i!=k)
    return True
def link(P,Pp,B,M,o,delta,eps,theta):
    """B in the plane z=0. returns dict member -> set of signs, after repair (delta), turn (theta rational) and map (eps)."""
    B1=[tuple(b[r]+delta*(b[r]-o[r]) for r in range(3)) for b in B]
    c,s=Fr(1-theta**2)/(1+theta**2),Fr(2*theta)/(1+theta**2)
    T=lambda z:(c*z[0]-s*z[1],s*z[0]+c*z[1],z[2])
    P2=list(map(T,P));Q2=list(map(T,Pp));B2=list(map(T,B1))
    X=[(1+eps*b[0],b[1]) for b in B2]
    Pt=[(p[2],p[0]+1/eps,p[1]) for p in P2]; Qt=[(q[2],q[0]-1/eps,q[1]) for q in Q2]
    neg=lambda L:[(a,b,-c) for a,b,c in L]
    Pm,Qm,Xm=neg(Pt),neg(Qt),[(t,-h) for t,h in X]
    out={}
    for m in M:
        r=(pp_member(*m,Pt,Qt,X),pp_member(*m,Pm,Qm,Xm))
        out[m]=r
    return out
def greedy(M):
    best=[]
    for _ in range(30):
        L=list(M);rnd.shuffle(L);u=set();F=[]
        for i,j,k in L:
            a=(('pq',i,j),('p',i,k),('q',j,k))
            if not any(x in u for x in a): u.update(a);F.append((i,j,k))
        if len(F)>len(best):best=F
    return best
def ri(a):return Fr(rnd.randint(-a,a))
def sph(R):
    while 1:
        z=[rnd.gauss(0,1) for _ in range(3)];n=math.sqrt(sum(x*x for x in z))
        if n>.1:return tuple(Fr(round(R*x/n)) for x in z)
def uniq(L):return list(dict.fromkeys(L))
def inst(kind,n):
    if kind=='box': P=[(ri(1000),)*0+(ri(1000),ri(1000),ri(1000)) for _ in range(n)];Q=[(ri(1000),ri(1000),ri(1000)) for _ in range(n)];B=[(ri(2200),ri(2200),Fr(0)) for _ in range(n)]
    if kind in('sphere','offplane'):
        P=[sph(1000) for _ in range(n)];Q=[sph(1000) for _ in range(n)];B=[]
        z=Fr(0) if kind=='sphere' else Fr(rnd.randint(-1800,1800))
        rad=math.sqrt(4e6-float(z)**2)
        for _ in range(n):
            a=rnd.uniform(0,2*math.pi);r=rad*rnd.uniform(.95,1.25);B.append((Fr(round(r*math.cos(a))),Fr(round(r*math.sin(a))),Fr(0)))
        P=[(p[0],p[1],p[2]-z) for p in P]
    if kind=='arcs':  # two crossed parabola arcs, hubs on a flat ring above the saddle (many members at few hubs)
        h=n
        P=[(Fr(i*100),ri(3),Fr(-i*i*10)+ri(2)) for i in range(n)];Q=[(ri(3),Fr(i*100),Fr(-i*i*10)+ri(2)) for i in range(n)]
        cut=Fr(rnd.randint(-15*n*n//2,-n*n)) # B in horizontal plane z=cut around the cap
        rad=math.sqrt(max(1,-float(cut))/10)*100
        B=[]
        for _ in range(h):
            a=rnd.uniform(0,2*math.pi);r=rad*rnd.uniform(1.0,1.15);B.append((Fr(round(r*math.cos(a))),Fr(round(r*math.sin(a))),Fr(0)))
        P=[(p[0],p[1],p[2]-cut) for p in P]
    if kind=='roof':  # tilted crossed arcs, B in a steep plane (cone-like cut)
        P=[(Fr(-i*i*10)+ri(4),Fr(i*100),ri(30)+Fr(rnd.randint(0,1)*60)) for i in range(-(n//2),n-n//2)]
        Q=[(Fr(-i*i*10)+ri(4),ri(30),Fr(i*100)) for i in range(-(n//2),n-n//2)]
        B=[]
        for _ in range(n):
            y=rnd.randint(-60*n,60*n);B.append((Fr(round(-y*y/1000+rnd.uniform(0,40))),Fr(y),Fr(0)))
    if kind.startswith('grid'):
        g=int(kind[4:]);P=[tuple(ri(g) for _ in range(3)) for _ in range(n)];Q=[tuple(ri(g) for _ in range(3)) for _ in range(n)]
        B=[(ri(2*g),ri(2*g),Fr(0)) for _ in range(n)]
    if kind=='hubs=sums':
        P=[tuple(ri(2) for _ in range(3)) for _ in range(n)];Q=[tuple(ri(2) for _ in range(3)) for _ in range(n)]
        S=[add(p,q) for p in P for q in Q];z=rnd.choice([max(s[2] for s in S),0,S[0][2]])
        P=[(p[0],p[1],p[2]-z) for p in P];S=[(s[0],s[1],s[2]-z) for s in S]
        C=[s for s in S if s[2]==0];rnd.shuffle(C);B=C[:n//2+1]+[(ri(5),ri(5),Fr(0)) for _ in range(n-n//2-1)]
    if kind=='allflat':
        P=[(ri(4),ri(4),Fr(0)) for _ in range(n)];Q=[(ri(4),ri(4),Fr(0)) for _ in range(n)];B=[(ri(9),ri(9),Fr(0)) for _ in range(n)]
    if kind=='Bline':
        P=[tuple(ri(3) for _ in range(3)) for _ in range(n)];Q=[tuple(ri(3) for _ in range(3)) for _ in range(n)];B=[(ri(9),Fr(0),Fr(0)) for _ in range(n)]
    if kind=='allline':
        P=[(ri(4),Fr(0),Fr(0)) for _ in range(n)];Q=[(ri(4),Fr(0),Fr(0)) for _ in range(n)];B=[(ri(9),Fr(0),Fr(0)) for _ in range(n)]
    return uniq(P),uniq(Q),uniq(B)
def run(kind,n,reps):
    tot=Counter();maxf=0
    for _ in range(reps):
        P,Q,B=inst(kind,n); geo,strict=m3_members(P,Q,B)
        fam0=greedy(geo);maxf=max(maxf,len(fam0))
        tot['geo']+=len(geo);tot['not strict']+=len(geo-strict)
        # repair: hubs without a member away; members whose sum is a hub are dropped
        used=sorted({k for _,_,k in geo});ix={k:r for r,k in enumerate(used)};B1=[B[k] for k in used];Bs=set(B1)
        # corners of Q among hubs: keep only hubs with members (others have none), then recheck nothing is lost
        M={(i,j,ix[k]) for i,j,k in geo}
        if len(B1)<=2: tot['<=2 hubs: members']+=len(M);tot['<=2 hubs inst']+=1;continue
        lost={m for m in M if add(P[m[0]],Q[m[1]]) in Bs};tot['dropped, sum = hub']+=len(lost)
        assert len({(i,j) for i,j,_ in lost})<=len(B1)
        fl=[m for m in fam0 if add(P[m[0]],Q[m[1]]) in Bs];assert len(fl)<=len(B1);tot['family']+=len(fam0);tot['family dropped']+=len(fl)
        keep=M-lost; o=tuple(sum(b[r] for b in B1)/len(B1) for r in range(3))
        done=False
        for e in (5,8,12,16,22,30):
            delta=Fr(1,10**e) if (geo-strict) else Fr(0)
            res=link(P,Q,B1,keep,o,delta,Fr(1,10**(2*e)),Fr(rnd.randint(100,900),1009))
            if all(True in r for r in res.values()): done=True;break
        tot['kept']+=sum(True in r for r in res.values());tot['LOST']+=sum(True not in r for r in res.values())
        tot['eta3>0 only']+=sum(r[0] is True and r[1] is not True for r in res.values());tot['eta3<0 only']+=sum(r[1] is True and r[0] is not True for r in res.values());tot['both signs']+=sum(r==(True,True) for r in res.values())
        tot['instances']+=1
        # without the hub repair (delta = 0): how many non strict members die
        if geo-strict:
            r0=link(P,Q,B1,keep,o,Fr(0),Fr(1,10**(2*e)),Fr(rnd.randint(100,900),1009));tot['would die without the repair']+=sum(True not in r for r in r0.values())
    print(kind,'n=%d'%n,'best greedy family %d'%maxf,dict(tot),flush=True)
if __name__=='__main__':
    for a in [('box',6,20),('sphere',6,20),('sphere',10,8),('offplane',8,12),('arcs',8,10),('arcs',12,4),('roof',9,8),('grid1',4,40),('grid2',5,40),('grid3',7,20),('hubs=sums',5,60),('hubs=sums',7,25),('allflat',5,30),('Bline',5,30),('allline',4,10)]: run(*a)
