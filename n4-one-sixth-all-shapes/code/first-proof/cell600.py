# FLOAT test of the corner-removal identity on the 600-cell (corners moved by about 1e-4) with the degree-191 map (sqrt5 -> -sqrt5)
import numpy as np, itertools, sys
from scipy.spatial import ConvexHull
rng=np.random.default_rng(1)
def pts(s):
    f=(1+s)/2; g=(1-s)/2   # tau and its conjugate; 1/tau = -g
    L=[]
    for i in range(4):
        for e in (1,-1): v=[0]*4; v[i]=e; L.append(v)
    for e in itertools.product((.5,-.5),repeat=4): L.append(list(e))
    for p in itertools.permutations(range(4)):
        if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2: continue
        for e in itertools.product((1,-1),repeat=3):
            b=[e[0]*f/2,e[1]*.5,e[2]*(-g)/2,0]; L.append([b[p[i]] for i in range(4)])
    return np.array(L)
r5=5**.5; P=pts(r5)+rng.normal(size=(120,4))*1e-4; C=pts(-r5)+rng.normal(size=(120,4))*1e-6
n=120
def facets(idx):
    H=ConvexHull(P[idx]); return {tuple(sorted(idx[i] for i in s)) for s in H.simplices}
K=facets(list(range(n))); E={e for t in K for e in itertools.combinations(t,2)}
det=np.linalg.det
def o(t,inside):  # orientation of tetrahedron t seen from an inside point
    return np.sign(det(np.vstack([P[list(t)]-inside])))
ctr=np.zeros(4)
s={t:np.sign(det(P[list(t)]))*np.sign(det(C[list(t)])) for t in K}
z=rng.normal(size=4); cnt=[0]*5
for t in K: cnt[int((np.linalg.solve(C[list(t)].T,z)<0).sum())]+=s[t]
sg=1 if cnt[0]>0 else -1
d=sg*cnt[0]; X=sg*cnt[1]; q=sum(1 for t in K if s[t]*sg<0)
N=[0]*5; isum=0; W=0
for v in range(n):
    Nv=facets([i for i in range(n) if i!=v])-K; w=0; m=len({x for t in K if v in t for x in t})-1
    inner={e for t in Nv for e in itertools.combinations(t,2)}-E; isum+=len(inner)
    for t in Nv:
        a=0
        for k in range(4):
            T=[t[j] for j in range(4) if j!=k]+[v]
            side=np.sign(det(P[T[:3]+[t[k]]]-P[v]))      # which side t[k] lies of the tetrahedron T
            # orientation: triangle+v ordered so that inside is on the same side as for the origin-type rule
            a+= sg*side*np.sign(det(C[T]))*ORI>0 if 'ORI' in globals() else 0
        N[a]+=1
    W+=m
if 1:
    # fix the global orientation constant from one surface tetrahedron, then recount
    t=next(iter(K)); w=next(x for x in range(n) if x not in t)
    ORI=None
    T=list(t); side=np.sign(det(np.vstack([P[T[0]]-P[T[3]],P[T[1]]-P[T[3]],P[T[2]]-P[T[3]],P[w]-P[T[3]]])))
    ORI=np.sign(det(P[T]))*side   # rule: s = ORI*side*sign det C
    N=[0]*5; bad=0
    for v in range(n):
        Nv=facets([i for i in range(n) if i!=v])-K; loc=[0]*5
        for t in Nv:
            a=0
            for k in range(4):
                T=[t[j] for j in range(4) if j!=k]+[v]
                side=np.sign(det(np.vstack([P[T[0]]-P[v],P[T[1]]-P[v],P[T[2]]-P[v],P[t[k]]-P[v]])))
                a+= sg*ORI*side*np.sign(det(C[T]))>0
            N[a]+=1; loc[a]+=1
        bad+= (loc[4]-loc[0]!=7)
print("V,E,F",n,len(E),len(K),"d",d,"X",X,"q",q,"N",N,"links with w!=7:",bad,"inner sum",isum,"missing",n*(n-1)//2-len(E))
print("identity 4d = F-2q+(N1-N3)/2-X' :",4*d, len(K)-2*q+(N[1]-N[3])/2-X, " bound",(2*n*n-7*n)/12)
