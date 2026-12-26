# Theorem F'': exact integer test. W = first three coordinates of R^5.
import random, sys
from itertools import combinations
from functools import cmp_to_key
from math import gcd,isqrt
def cr(a,b): return a[0]*b[1]-a[1]*b[0]
def dt(a,b): return a[0]*b[0]+a[1]*b[1]
def null(rows):
    from fractions import Fraction as Fr
    M=[list(map(Fr,r)) for r in rows]; piv=[]; r=0
    for c in range(5):
        k=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; M[r]=[x/M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: M[i]=[a-M[i][c]*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    free=[c for c in range(5) if c not in piv]; out=[]
    for f in free:
        v=[Fr(0)]*5; v[f]=Fr(1)
        for i,c in enumerate(piv): v[c]=-M[i][f]
        d=1
        for x in v: d=d*x.denominator//gcd(d,x.denominator)
        out.append([int(x*d) for x in v])
    return out
def cone(cs):
    # open cone {w in R^2: w.c>0 for all c}; returns two bounding rays or None
    if any(c==(0,0) for c in cs): return None
    lo=hi=cs[0]
    for c in cs[1:]:
        # maintain that all lie in wedge from lo to hi ccw, angle<pi
        a,b=cr(lo,c),cr(c,hi)
        if cr(lo,hi)==0:
            if a==0:
                if dt(lo,c)<0: return None
            elif a>0: hi=c
            else: lo=c
        elif a>=0 and b>=0: pass
        elif a>0: hi=c      # beyond hi
        elif b>0: lo=c
        else: return None
        if cr(lo,hi)<0 or (cr(lo,hi)==0 and dt(lo,hi)<0): return None
    return (hi[1],-hi[0]),(-lo[1],lo[0]),tuple(p+q for p,q in zip(hi,lo))   # rays: rotate hi by -90, lo by +90
def half(v): return 0 if (v[1]>0 or (v[1]==0 and v[0]>0)) else 1
def cmpdir(a,b):
    if half(a)!=half(b): return half(a)-half(b)
    c=cr(a,b); return -1 if c>0 else (1 if c<0 else 0)
def run(rng,nx,m,small,mode):
    h=lambda t:t*t
    if mode==0: X=[(1,t,t*t,0,0) for t in rng.sample(range(-9,10),nx)]
    else:
        X=[]
        while len(X)<nx:
            a,b=rng.randint(-9,9),rng.randint(-9,9)
            if 60<=a*a+b*b<=90 and (1,a,b,0,0) not in X: X.append((1,a,b,0,0))
    Z=[]
    while len(Z)<m:
        if small: d=(rng.randint(-2,2),rng.randint(-2,2))
        else: d=(rng.randint(-30,30),rng.randint(-30,30))
        if d==(0,0): continue
        if mode==0:
            t=rng.randint(-9,9); z=(1,t,t*t+rng.randint(0,3)+ (d[0]*d[0]+d[1]*d[1])//(9 if small else 60),)+d
        else: z=(1,rng.randint(-9,9),rng.randint(-9,9))+d
        if z not in Z: Z.append(z)
    order=sorted(range(m),key=cmp_to_key(lambda i,j:cmpdir(Z[i][3:],Z[j][3:]) or i-j))
    pos={z:i for i,z in enumerate(order)}
    F=[]
    for x in range(nx):
        for z,w in combinations(range(m),2):
            N=null([X[x],Z[z],Z[w]])
            if len(N)!=2: continue
            oth=[X[k] for k in range(nx) if k!=x]+[Z[k] for k in range(m) if k not in(z,w)]
            C=cone([tuple(sum(a*b for a,b in zip(n,o)) for n in N) for o in oth])
            if C is None: continue
            ends=[tuple(r[0]*N[0][i]+r[1]*N[1][i] for i in range(3)) for r in C]
            F.append((x,z,w,ends))
    st=dict(faces=len(F),viol=0,opp=0,tie=0,maxsum=0)
    # tests at one restriction: for each x param of pencil by linear functions on W vanishing at x
    byx={}
    for f in F: byx.setdefault(f[0],[]).append(f)
    def between(v,e):  # v strictly inside open planar cone e (vectors in the 2-dim pencil, embedded in R^3)
        o=X[(xx+1)%nx]; o2=None
        A=proj(e[0]);B=proj(e[1]);v=proj(v); s=cr(A,B)
        if s==0: return dt(A,B)>0 and False
        return cr(A,v)*s>0 and cr(v,B)*s>0
    def proj(v): return (v[1],v[2])   # y0 = -(..) determined because X has first coordinate 1
    lv=[]
    for xx,fs in byx.items():
        cand=[]
        es=[e for f in fs for e in f[3][:2]]
        for _ in range(12):
            e,g=rng.choice(es),rng.choice(es); a,b=rng.randint(1,5),rng.randint(1,5)
            cand.append(tuple(a*i+b*j for i,j in zip(e,g)))
        single={}
        for f in fs:
            A,B=map(proj,f[3][:2])
            if cr(A,B)==0:
                single[id(f)]=f[3][2]; cand.append(single[id(f)])
        for v in cand:
            sm=lambda e:cr(proj(e),proj(v))==0 and dt(proj(e),proj(v))>0
            on=[f for f in fs if (sm(single[id(f)]) if id(f) in single else between(v,f[3]))]
            tot=0; hasopp=False
            for (_,z,w,_) in on:
                a,b=Z[z][3:],Z[w][3:]; c=cr(a,b)
                if c==0 and dt(a,b)<0: hasopp=True; st['opp']+=1; continue
                if c<0 or (c==0 and z>w): z,w=w,z
                if c==0: st['tie']+=1
                tot+=(pos[w]-pos[z]-1)%m
            if tot>m or (hasopp and len(on)>1): st['viol']+=1
            st['maxsum']=max(st['maxsum'],tot)
    # family: one x per pair z,w, chosen greedily to use few levels
    pairs={}
    for f in F: pairs.setdefault((f[1],f[2]),[]).append(f)
    T=[rng.choice(v) for v in pairs.values()]
    L=0
    for xx in range(nx):
        iv=[f[3] for f in T if f[0]==xx]
        if not iv: continue
        iv2=[]
        for e in iv:
            A,B=proj(e[0]),proj(e[1]); 
            if cr(A,B)<0:A,B=B,A
            if cr(A,B)==0:
                e_=proj(e[2]); A=B=e_
            iv2.append((A,B,cr(A,B)==0))
        iv2.sort(key=cmp_to_key(lambda a,b:-1 if cr(a[1],b[1])>0 else (1 if cr(a[1],b[1])<0 else 0)))
        last=None
        for A,B,sg in iv2:
            if last is None or cr(A,last)<0 or (cr(A,last)==0): L+=1; last=B
    st['T']=len(T); st['L']=L
    if T and (len(T)-m>0) and (len(T)-m)**2>4*m*m*L: st['viol']+=1000
    return st
if __name__=="__main__":
    seed=int(sys.argv[1]); rng=random.Random(seed); tot={}
    best=0; n=0
    import time; t0=time.time()
    while time.time()-t0<float(sys.argv[2]):
        nx=rng.randint(3,9); m=rng.randint(4,13); s=run(rng,nx,m,rng.random()<.6,rng.randint(0,1)); n+=1
        for k in('faces','viol','opp','tie','T','L'): tot[k]=tot.get(k,0)+s[k]
        if s['L']: best=max(best,s['T']/(2*m*s['L']**.5+m))
        tot['maxsum/m']=max(tot.get('maxsum/m',0),s['maxsum']/m)
    print("configs",n,tot,"max |T|/bound",round(best,3))
