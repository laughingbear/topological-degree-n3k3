# exact whole-number tests of (H), (W), the exact identities and the final bound, n=5
import sys,random,itertools,numpy as np
from fractions import Fraction
from scipy.spatial import ConvexHull
def det(M):
    M=[list(map(int,r)) for r in M];n=len(M);s=1;pr=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k];s=-s;break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//pr
        pr=M[k][k]
    return s*M[-1][-1]
def surf(X,idx):
    """exactly checked surface; returns list of (facet tuple sorted, eps) eps=orientation"""
    H=ConvexHull(np.array([X[i] for i in idx],dtype=float));out=[]
    for f in H.simplices:
        t=tuple(sorted(idx[i] for i in f));sg=None
        for w in idx:
            if w in t: continue
            d=det([[1]+list(X[i]) for i in t]+[[1]+list(X[w])])
            if d==0: return None
            if sg is None: sg=d>0
            elif sg!=(d>0): return None
        out.append((t,1 if sg else -1))
    if len({t for t,_ in out})!=len(out): return None
    # closed: each ridge twice
    from collections import Counter
    c=Counter(r for t,_ in out for r in itertools.combinations(t,4))
    if set(c.values())!={2}: return None
    return out
def sgn(x): return (x>0)-(x<0)
def test(X,C):
    V=len(X);K=surf(X,list(range(V)))
    if K is None or len({i for t,_ in K for i in t})<V: return None
    for S in itertools.combinations(range(V),5):
        if det([C[i] for i in S])==0: return None
    s={t:e*sgn(det([C[i] for i in t])) for t,e in K}
    u=[random.randint(-10**6,10**6) for _ in range(5)]
    def m(t):
        D=sgn(det([C[i] for i in t]));k=0
        for a in range(5):
            r=[C[i] for i in t];r[a]=u;z=sgn(det(r))
            if z==0: raise ValueError
            k+=(z==D)
        return k
    S=[0]*6
    for t in s: S[m(t)]+=s[t]
    if S[0]!=S[5] or S[1]!=S[4] or S[2]!=S[3]: raise AssertionError('S symmetric')
    d,x=S[5],S[4];p=sum(v>0 for v in s.values());q=len(s)-p;F=p+q
    E=len({e for t in s for e in itertools.combinations(t,2)});f2=len({e for t in s for e in itertools.combinations(t,3)})
    assert F==2*E-6*V+12 and f2==2*F+2*V-4
    n=[0]*6;I=0;N=0;Ed={e for t in s for e in itertools.combinations(t,2)}
    Kset=set(s)
    for v in range(V):
        Q=surf(X,[i for i in range(V) if i!=v])
        if Q is None: return None
        for t,e in Q:
            if t in Kset: continue
            N+=1;a=0
            for j in range(5): # facet of t opposite t[j]; orientation induced: outer, sign of (C_v, x)
                r=t[:j]+t[j+1:]; a+= e*(-1)**j*sgn(det([C[v]]+[C[i] for i in r]))>0
            n[a]+=1
        I+=len({e for t,_ in Q for e in itertools.combinations(t,2)}-Ed)
    # sign convention: check border facets: number positive total; fix by comparing n5-n0
    M=V*(V-1)//2-E
    return dict(V=V,F=F,E=E,M=M,I=I,N=N,d=d,x=x,p=p,q=q,n=n)
def check(r):
    d,x,p,q,n,V=r['d'],r['x'],r['p'],r['q'],r['n'],r['V']
    assert r['N']==5*r['F']-4*r['E']+2*r['I']+6*V, 'N'
    e1=n[5]-n[0]==5*d+x; e2=n[4]-n[1]==-7*d+x+p-q; e3=n[3]-n[2]==2*(p-q)-4*d-8*x
    W=2*(6*d+2*x)<=2*(3*p+2*q)-(2*r['F']+2*V-4); Wm=2*(-6*d-2*x)<=2*(3*q+2*p)-(2*r['F']+2*V-4)
    H=abs(5*d+x)+abs(-7*d+x+p-q)+abs(2*(p-q)-4*d-8*x)<=r['N']
    B=32*abs(d)<=10*V*(V-1)-70*V+152 and r['I']<=5*r['M']
    return e1,e2,e3,W,Wm,H,B
if __name__=='__main__':
    random.seed(int(sys.argv[1]));from collections import Counter
    c=Counter();mx=Counter();nt=int(sys.argv[2]);Ir=0
    while sum(c.values())<nt:
        V=random.randint(7,11);mode=random.random()
        if mode<.4: ts=random.sample(range(-12,13),V);X=[(t,t*t,t**3,t**4,t**5) for t in ts]
        else: X=[tuple(int(round(1000*g/np.linalg.norm(G))) for g in G) for G in np.random.RandomState(random.randint(0,10**9)).normal(size=(V,5))]
        B=9;C=[tuple(random.randint(-B,B) for _ in range(5)) for _ in range(V)]
        if random.random()<.5: # alternating curve type
            ts=random.sample(range(-9,10),V);ts.sort();C=[tuple((-1)**i*t**k for k in range(5)) for i,t in enumerate(ts)]
        r=test(X,C)
        if r is None: continue
        k=check(r);c[k]+=1;mx[(r['V'],abs(r['d']))]+=1
        if r['M']: Ir=max(Ir,r['I']/r['M'])
        if not all(k) and c[k]<3: print(k,r)
    print(c);print(sorted(mx.items()));print('max I/M',Ir)
