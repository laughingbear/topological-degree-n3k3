import numpy as np
from lp import feas, mpow
T=25
def row_ok(G,c,h,B,j,idx,tol=1e-9):
    """B: dict j->b_j. row idx=j."""
    eqs=[B[j],c,mpow(G,-j)@h]
    ine=[B[k] for k in B if k!=j]
    ine+=[mpow(G,t)@c for t in range(-T,T+1) if t]
    ine+=[mpow(G,-j-s)@h for s in range(-T,T+1) if s]
    return feas(eqs,ine,5)>tol
if __name__=="__main__":
    rng=np.random.default_rng(11)
    # (a) 4-row diag: eigenvalues l0<..<l4, non-row coordinate 0, c pattern (+,-,-,+,+), h pattern same
    found=None
    for trial in range(3000):
        lam=np.sort(np.exp(rng.normal(scale=.6,size=5))); G=np.diag(lam)
        c=np.array([1,-1,-1,1,1])*np.exp(rng.normal(size=5)); h=np.array([1,-1,-1,1,1])*np.exp(rng.normal(size=5))
        B={j:np.eye(5)[j] for j in range(1,5)}
        if all(row_ok(G,c,h,B,j,j) for j in B): found=(lam,c,h);break
    print("(a) 4-row diag example found at trial",trial if found else None)
    if found:
        lam,c,h=found; G=np.diag(lam)
        B5={j:np.eye(5)[j] for j in range(5)}
        print("    same data, add row 0 (5 rows): feasible rows", [j for j in B5 if row_ok(G,c,h,B5,j,j)])
    # (c) 3-dim eigenspace, W diag(mu,rho), many rows in E: count feasible
    mx=0
    for trial in range(150):
        mu,rho=rng.uniform(.3,.95),rng.uniform(1.05,3); G=np.diag([1,1,1,mu,rho])
        ang=np.linspace(0,2*np.pi,8,endpoint=False)+rng.uniform(0,1)
        rows=[np.array([1,.6*np.cos(a),.6*np.sin(a),0,0]) for a in ang]   # 8 rays on a circular cone in E
        J=list(range(-3,5)); B=dict(zip(J,rows))
        c=rng.normal(size=5); j0=int(rng.integers(-3,5))
        h=rng.normal(size=5); h[3:]=(mpow(G,j0)@c)[3:]*np.exp(rng.normal(scale=.3,size=2))
        g=[j for j in J if row_ok(G,c,h,B,j,j)]
        mx=max(mx,len(g))
    print("(c) 3-dim eigenspace, 8 rows offered: max feasible rows =",mx)
