# P883: identities on shapes with missing edges (exact)
import random,sys,time
from fractions import Fraction as F
from shapes import *
rng=random.Random(int(sys.argv[1]));t0=time.time();res={};info=[];tested=0;cir=0;circ_clean=0;costly=0;minD=99
def note(k,ok):
    a=res.setdefault(k,[0,0]);a[0]+=1;a[1]+=not ok
def numedges(s): return len(s.edges)
def exp_i(s): # expected sum of i over random order = sum over (v subset) -- computed through pairs: use m_s formula by enumerating subsets
    V=s.V;m={}
    from itertools import combinations
    out=F(0);ms={5:F(0)}
    for k in range(6,V+1):
        tot=0;c=0
        for Sx in combinations(range(V),k):
            c+=1;Ss=set(Sx);E=set()
            for T in combinations(Sx,4):
                P,N=s.B[T]
                if not(P&Ss) or not(N&Ss): E|=set(combinations(T,2))
            tot+=k*(k-1)//2-len(E)
        ms[k]=F(tot,c);out+=ms[k]*F(k-2,k)-ms[k-1]
    return out
def analyse(s):
    global cir,circ_clean,costly,minD
    V=s.V;M=V*(V-1)//2-len(s.edges)
    A=s.degree();d=A[0];q=sum(s.facesign(T)<0 for T in s.surf);D=A[1]+F(q,2);minD=min(minD,D)
    DEF=[2,0,1,2,0];sd=0;z=0;jm=0;ev=F(0);nh=0;I=0;j1=0;holes={v:[] for v in range(V)}
    for T in C(range(V),4):
        for B in s.B[T]:
            for v in B:
                S=(v,)+T;l=[s.lam(S,i) for i in range(5)]
                if l.count(1)%2==0: ev+=pi(len(B))
                if len(B)==1:
                    nh+=1;a=l[1:].count(1);sd+=DEF[a];z+=4-a
                    inn={y:tuple(sorted((v,)+tuple(x for x in T if x!=y))) not in s.surfset for y in T};j=sum(inn.values());jm+=j-2;j1+=j==1
                    holes[v].append((T,l,inn))
    newp=[]
    for v in range(V):
        E=set(frozenset(e) for T,_,_ in holes[v] for e in C(T,2))
        for e in E:
            if e not in s.edges: newp.append((v,e))
    I=len(newp)
    note('P692 identity',7*V+M+(3*M-I)+F(5,2)*q+3*D+sd==2*V*V-12*d)
    note('I<=3M',I<=3*M);note('D>=0',D>=0)
    si=exp_i(s);note('2D=V-3-Ei+sum pi',2*D==V-3-si+ev);note('Ei<=M',si<=M)
    note('section1 inequality',2*V*V-12*d>=F(31,4)*V-F(9,4)+F(M,4)+(3*M-I)+F(5,2)*q+sd+F(3,4)*ev)
    note('hole pairs = V(V-4)-2M+I',nh==V*(V-4)-2*M+I)
    note('sum z = V(V-5)-2M+2I+4q',z==V*(V-5)-2*M+2*I+4*q)
    note('sum(j-2) = -2V+2I',jm==-2*V+2*I)
    E3=sum(len(ring(s,*sorted(e)))==3 for e in s.edges);note('|2E3-n1|<=2I',0<=2*E3-j1<=2*I)
    tmax=0
    for v,e in newp:
        x,y=sorted(e);cc=[h for h in holes[v] if x in h[0] and y in h[0]];cir+=1;tmax=max(tmax,len(cc))
        allc=True;n5=nx=neg=0
        for T,l,inn in cc:
            lt=dict(zip(T,l[1:]))
            neg+=sum(lt[a]<0 for a in T if a not in(x,y))
            if min(l)>0:n5+=1
            elif l.count(1)==1 and l[0]<0 and all(inn[a] for a in T if lt[a]<0):
                if lt[x]>0 or lt[y]>0: nx+=1
            else: allc=False
        note('t circle faces negative from exactly one side',neg==len(cc))
        if allc:
            circ_clean+=1;costly+=nx;note('#5=#x on clean circle',n5==nx)
    # P881 fans: n1-n3=2-2i in fans
    return V,M,I,tmax
if __name__=='__main__':
    TL=float(sys.argv[2])
    while time.time()-t0<TL:
        V=rng.choice([7,8,9]);X=grow(V,rng,neigh=False);nz=rng.choice([500,4000,15000]);c=[sum(v[i] for v in X)//V for i in range(4)]
        if rng.random()<.3: c=[a+rng.randint(-9000,9000) for a in c]
        try:s=Shape(X,[tuple(x-a+rng.randint(-nz,nz) for x,a in zip(v,c)) for v in X])
        except ValueError: continue
        info.append(analyse(s))
    print(len(info),'shapes, with missing edges:',sum(i[1]>0 for i in info),'new pairs',cir,'all-clean circles',circ_clean,'costly elements in them',costly,'min D',minD)
    for k,v in res.items(): print('  %-50s tested %d failed %d'%(k,*v))
