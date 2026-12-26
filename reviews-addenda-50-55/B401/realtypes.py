"""real shapes, random/climbed vectors: every tetrahedron whose border triangles are clean must have table value <= its damage (min 3);
also occurrences of the patterns of a file with all border triangles clean must have damage >= rho.  python3 realtypes.py FILE.pat seconds seed"""
import sys,time
from direct import *
from brute import Matcher,FACE
from signmodel import read_patterns
TAB=np.fromfile('table.bin',np.uint8).reshape(81,16384)
rng=np.random.default_rng(int(sys.argv[3]));t0=time.time();T=float(sys.argv[2]);M=Matcher([p for p in read_patterns(sys.argv[1])])
cnt=[0]*4;st_=0;occ=0;tight=0;bad=0;deg={}
def info(s):
    B=s.border();cl={}
    for e,t,i in B: cl[frozenset(s.pos[c] for c in t)]=(e,s.clean(e,t),t)
    return cl
while time.time()-t0<T:
    V=int(rng.integers(7,11));X,F=walk(start(V,rng),rng,60)
    pq=None;stars=[(p,q) for p,q in I.permutations(range(V),2) if sum(p in f and q in f for f in F)>=5]
    for _ in range(12):
        p,q=stars[rng.integers(len(stars))];W=rng.normal(size=(V,4))
        def score(W):
            s=Star(X,W,F,p,q);c=info(s);return sum(v[1] is not None for v in c.values()),s,c
        b=score(W)
        for it in range(120):                 # climb: many clean triangles
            Y=W.copy();i=rng.integers(V);Y[i]=rng.normal(size=4) if rng.random()<.5 else Y[i]+.3*rng.normal(size=4);c=score(Y)
            if c[0]>=b[0]: b,W=c,Y
            if it%10==9:
                n,s,cl=b;D=s.damage();st_+=1;k=s.k;good=set()
                for i,x in enumerate(s.N):
                    c=[s.R[y] for y in x];kd=[cl.get(frozenset(x[j] for j in FACE[f])) for f in range(4)]
                    if any(z is not None and z[1] is None for z in kd): continue
                    good.add(i);stt=sum(3**f*(1+z[1][2]) for f,z in enumerate(kd) if z)
                    see=lambda u,v,z:s.g(s.p,s.q,c[u],c[v],c[z])*s.chi(s.p,s.q,c[u],c[v]);bt=0
                    for j,a in enumerate(((0,1,2),(1,2,3),(2,3,0),(3,0,1),(0,2,1),(1,3,0))): bt|=(see(*a)>0)<<j
                    for f in range(4):
                        t=[c[j] for j in FACE[f]];bt|=(s.g(s.p,*t,s.q)*s.chi(s.p,*t)>0)<<(6+f);bt|=(s.g(s.q,*t,s.p)*s.chi(s.q,*t)>0)<<(10+f)
                    e=int(TAB[stt,bt]);cnt[e]+=1
                    if e>min(3,D[i]): bad+=1;print('TYPE CONTRADICTION',x,kd,e,D)
                bd={t:((z[1][0] if z[1][0][0]!='1' else '1:%d'%s.pos[int(z[1][0][2:])]),int(z[1][2]),0,0) if z[1] else ('none',0,0,0) for t,z in cl.items()}
                canon=[min(n,(n[2],n[3],n[0],n[1])) for n in s.N]
                for pt,rho,ix in M.occ(k,canon,bd):
                    if all(i in good for i in ix):
                        occ+=1;d=sum(D[i] for i in ix);tight+=(d==rho);deg[pt]=deg.get(pt,0)+1
                        if d<rho: bad+=1;print('PATTERN CONTRADICTION',pt,rho,d,X.tolist(),W.tolist(),p,q)
print('stars',st_,'tetrahedra with all border triangles clean, by table value',cnt,'pattern occurrences',occ,'with damage exactly rho',tight,'patterns seen',len(deg),'contradictions',bad)
