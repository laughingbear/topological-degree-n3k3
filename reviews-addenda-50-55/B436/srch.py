import numpy as np,sys,math,time
from R import BASE
def facets(m,J,V=None):
    """facets up to shift by 2 (rep contains 0 or 1 in 'pair'), labels ints; V=None: infinite"""
    n,o=BASE(m); red=lambda f:tuple(sorted(f))
    def cls(f):
        f=[x%V for x in f] if V else list(f)
        c=[]
        for x in f:
            r=x-(x%2); g=[(y-r) for y in f]; g=[y%V for y in g] if V else g
            c.append(tuple(sorted(g)))
        return min(c)
    C=set()
    for a in(0,1):
        for j in (range(a+2,a+V-1) if V else range(a+2,a+J)): C.add(cls((a,a+1,j,j+1)))
    O={cls(f) for f in o};N={cls(f) for f in n}
    assert O<=C,(O-C)
    return sorted((C-O)|N)
class Prob:
    def __init__(s,m,k=None,J=26,o=0,sg=1):
        s.k=k;V=2*k if k else None; F=[tuple(sg*x+o for x in f) for f in facets(m,J,V)]
        T=[]
        for f in F:
            rng=range(V) if k else range(min(f)-J//2,max(f)+J//2+1)
            fs={x%V for x in f} if k else set(f)
            T+=[f+(l,) for l in rng if l not in fs]
        s.T=np.array(T); s.F=np.array(F)
        d=np.ones(len(T))
        for i in range(5):
            for j in range(i):
                x=s.T[:,i]-s.T[:,j]
                d*= (2*np.sin(np.pi*x/V)*V/2/np.pi if k else x)
        s.norm=np.abs(d); s.sgn0=np.sign(d)   # Vandermonde orientation
        # inner side: for a cyclic facet unperturbed sign; for each facet take majority later
        idx={f:i for i,f in enumerate(F)}; s.fi=np.array([idx[t[:4]] for t in T]); s.nf=len(F)
    def vals(s,par):
        a_,a,b,c=par
        t=s.T; j=(t//2).astype(float); q=(t%2)==1
        if s.k:
            th=2*np.pi/s.k; cols=[np.ones(t.shape)]
            for w in(1,2):
                x=w*th; r=np.where(q,np.exp(-a*x*x+c*x**4),1.); ph=j*x+np.where(q,a_*x-b*x**3,0)
                cols+=[r*np.cos(ph),r*np.sin(ph)]
            sc=(th/2)**10   # per-label step
            M=np.stack(cols,-1); D=np.linalg.det(M)/sc*1.0
        else:
            y=j+np.where(q,a_,0); a2,b2,c2=(a*q,b*q,(c+a*a/2)*q)
            y0=j.mean(1,keepdims=True); y=y-y0
            M=np.stack([np.ones(t.shape),y,y**2+2*a2,y**3+6*a2*y+6*b2,y**4+12*a2*y*y+24*b2*y+24*c2],-1)
            D=np.linalg.det(M)*2**10
        return D/s.norm
    def score(s,par):
        v=s.vals(par)
        pos=np.full(s.nf,np.inf);neg=np.full(s.nf,np.inf)
        np.minimum.at(pos,s.fi,v);np.minimum.at(neg,s.fi,-v)
        g=np.maximum(pos,neg)
        return g.min(),np.minimum(g,0).sum()
def opt(P,x,it=3000,step=.05,seed=0,tm=60):
    R=np.random.default_rng(seed);x=np.array(x,float);b=P.score(x);st=step*np.array([1,.5,.3,.3]);t0=time.time();S=1.
    for i in range(it):
        y=x+R.normal(size=4)*st*S*R.choice([1,.3,.1,.03,.01,.001]);v=P.score(y)
        key=lambda u:(u[1] if u[1]<0 else 0,u[0])
        if key(v)>key(b): x,b=y,v
        if time.time()-t0>tm: break
    return x,b
if __name__=='__main__':
    from fit import params,load
    for hd,Q in load('FAMILY-two-orbits.txt'):
        k=len(Q)//2; m={18:7,20:7,32:7,36:7,22:13,24:15,40:31,28:11,48:15}[2*k]
        p=params(Q); s=p[0]
        if s<0: s+=1
        best=[]
        for (mm,sg,o) in [(m,1,0),(m,1,1),(m,-1,0),(m,-1,1)]:
            P=Prob(mm,k,o=o,sg=sg); best.append((P.score((s,)+p[1:]),mm,sg,o))
        best.sort(reverse=True,key=lambda z:(z[0][1],z[0][0])); print(2*k,(s,)+p[1:],best[0],best[1][0])
