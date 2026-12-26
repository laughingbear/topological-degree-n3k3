# test of Lemma S in repaired form
from real import *; from scipy.optimize import linprog
def go(K,M,tries):
  ok=0;lp=0
  N,Ts=grid(K,M); off=K; C=lambda k:K+k; A=lambda s:K+M+s
  zig=[(K-1,C(k),A(K+k)) for k in range(M-1)]
  for s in range(tries):
    P,v=solve(N,Ts+zig,s); P=P/np.abs(P).max(1,keepdims=True)
    I=[[int(round(1e6*c)) for c in p] for p in P]
    if not all(isface(I,T) for T in Ts+zig): continue
    ok+=1
    # functionals: random supporting ones by LP (max margin)
    def fn(T,extra=None):
        oth=[x for x in range(N) if x not in T]
        r=linprog([0]*5+[-1],A_ub=[list(-P[x])+[1] for x in oth],b_ub=[0]*len(oth),A_eq=[list(P[t])+[0] for t in T],b_eq=[0]*len(T),bounds=[(-1,1)]*5+[(None,None)])
        return r.x[:5]
    yr=[fn((K-1,C(k),A(K-1+k))) for k in range(M)]; yz=[fn(T) for T in zig]; ye=fn((K-1,C(M-1)))
    r=linprog([0]*5+[-1],A_ub=[list(-y)+[1] for y in yr]+[list(y)+[1] for y in yz+[ye]],b_ub=[0]*(2*M),bounds=[(-1,1)]*5+[(None,None)])
    if r.x[5]<1e-6: continue
    lp+=1; d=r.x[:5]
    for e in (1e-2,1e-3,1e-4,1e-5):
        b=P[K-1]+e*d
        # corner: functional y with y(b)=y(c)=0,>0 elsewhere; second y0 likewise; w with y(w)=0,y0(w)<0
        Q=np.vstack([P,b]); 
        for et in (1e-3,1e-4,1e-5,1e-6):
          for q in range(20):
            rng=np.random.default_rng(q)
            oth=[x for x in range(N) if x!=C(M-1)]
            def edge(c0):
                r=linprog(list(c0),A_ub=[list(-P[x]) for x in oth],b_ub=[-1e-5]*len(oth),A_eq=[list(P[C(M-1)]),list(b)],b_eq=[0,0],bounds=[(-1,1)]*5); return r.x if r.status==0 else None
            y1=edge(rng.normal(size=5)); y2=edge(rng.normal(size=5))
            if y1 is None or y2 is None: continue
            y=(y1+y2)/2; w=-(y1-(y1@y)/(y@y)*y)
            an=(b+P[C(M-1)])/2+et*w
            R=np.vstack([P[:K],b,P[K:],an]); J=[[int(round(1e12*c)) for c in p] for p in R]
            N2,T2=grid(K+1,M)
            if all(isface(J,T) for T in T2): return ok,lp,s,e,et
  return ok,lp,"none"
for K,M in ((2,2),(2,3),(3,3),(3,4)): print(K,M,"(zig solutions, LP solutions, seed, eps, eta)",go(K,M,60),flush=True)
