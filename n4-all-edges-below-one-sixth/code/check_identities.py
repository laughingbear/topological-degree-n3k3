# exact test of Lemmas 1 to 4 and of the count (5.1) on small shapes with all edges present (whole numbers only)
import random
from itertools import combinations
from fractions import Fraction as Fr
def det(M):
    M=[r[:] for r in M]; n=len(M); s=1; prev=1
    for i in range(n-1):
        if M[i][i]==0:
            for j in range(i+1,n):
                if M[j][i]!=0: M[i],M[j]=M[j],M[i]; s=-s; break
            else: return 0
        for j in range(i+1,n):
            for k in range(i+1,n): M[j][k]=(M[j][k]*M[i][i]-M[j][i]*M[i][k])//prev
        prev=M[i][i]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def run(V,rng):
    # shapes near the moment curve, moved, all edges kept only if tested below
    ts=sorted(rng.sample(range(-9,10),V)); X=[[1]+[t**i*20+rng.randint(-6,6) for i in range(1,5)] for t in ts]
    w=[[rng.randint(-30,30) for _ in range(4)] for _ in range(V)]
    if rng.random()<.5: w=[[(-1)**i*c for c in (20,20*ts[i],20*ts[i]**2,20*ts[i]**3)] for i in range(V)]; w=[[c+rng.randint(-3,3) for c in r] for r in w]
    O={}; C={}
    for S in combinations(range(V),5): O[S]=sg(det([X[i] for i in S]))
    for T in combinations(range(V),4): C[T]=sg(det([w[i] for i in T]))
    if 0 in O.values() or 0 in C.values(): return None
    def side(T,v):
        S=tuple(sorted(T+(v,))); return O[S]*(-1)**S.index(v)
    beyond={}
    for T in combinations(range(V),4):
        p=[v for v in range(V) if v not in T and side(T,v)>0]; n=[v for v in range(V) if v not in T and side(T,v)<0]
        beyond[T]=(p,n)
    K=[T for T in beyond if not beyond[T][0] or not beyond[T][1]]
    if len({e for T in K for e in combinations(T,2)})!=V*(V-1)//2: return None
    # sign of a surface tetrahedron: orientation by its empty side
    sK={T:(C[T] if not beyond[T][0] else -C[T]) for T in K}
    q=sum(1 for T in K if sK[T]<0)
    u=[rng.randint(-10**6,10**6) for _ in range(4)]
    d=0
    for T in K:
        cs=[sg(det([w[i] if i!=j else u for i in T]))*C[T] for j in T]
        if 0 in cs: return None
        if min(cs)>0: d+=sK[T]
    tot=Fr(17,2)*V-Fr(9,2)+Fr(5,2)*q; nh=z_=jj=j1=0
    for T in beyond:
        for sd in (0,1):
            B=beyond[T][sd]
            for v in B:
                S=tuple(sorted(T+(v,))); lam={}
                for i,s in enumerate(S):
                    F=S[:i]+S[i+1:]; lam[s]=(-1)**i*O[S]*C[F]
                    # empty side of F in the simplex S is opposite s: same rule as for K
                    lam[s]=C[F] if side(F,s)<0 else -C[F]
                pos=sum(x>0 for x in lam.values()); L=len(B)
                if pos%2==0: tot+=Fr(3,2)*Fr(24,L*(L+1)*(L+2)*(L+3)*(L+4))
                if L==1:
                    a=sum(lam[i]>0 for i in T); tot+=(2,0,1,2,0)[a]; nh+=1; z_+=4-a
                    j=sum(1 for i in T if tuple(sorted(set(S)-{i})) not in sK); jj+=j-2; j1+=(j==1)
    deg={}
    for T in K:
        for e in combinations(T,2): deg[e]=deg.get(e,0)+1
    E3=sum(1 for e in deg if deg[e]==3)
    m=[0]*7
    for T in K: m[sum(deg[e]==3 for e in combinations(T,2))]+=1
    ok=[tot==2*V*V-12*d, nh==V*(V-4), z_==V*(V-5)+4*q, jj==-2*V, j1==2*E3, 3*E3==len(K)-m[0]+m[2], m[3]==0, V<7 or 4*E3<=V*(V-3)]
    if V>=7:
        for (p,qq),k in deg.items():
            if k<4: continue
            ring={i for T in K if p in T and qq in T for i in T}-{p,qq}
            W=[T for T in beyond if {p,qq} in (set(beyond[T][0]),set(beyond[T][1]))]
            ok.append(len(W)==k-3 and all(set(T)<=ring for T in W))
            ok.append(sum(1 for A,B in combinations(W,2) if len(set(A)&set(B))==3)==k-4)
    return all(ok),d
rng=random.Random(5); n=bad=0; ds={}
for V in (6,7,8,9,10):
    c=0;t=0
    while c<(60 if V<9 else 25) and t<4000:
        t+=1; r=run(V,rng)
        if r is None: continue
        c+=1; n+=1; bad+=not r[0]; ds[V]=max(ds.get(V,0),abs(r[1]))
    print("V",V,"cases",c)
print("cases",n,"failures",bad,"largest |d|",ds)
