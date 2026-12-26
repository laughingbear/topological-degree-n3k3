# find 4M-1 points in space such that all M^2 grid members are faces of the convex hull; exact integer check
import numpy as np, sys, json
from scipy.optimize import minimize
from fractions import Fraction
M=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); T=[]
A=lambda i:i+M-1
B=lambda j:2*M-1+j
C=lambda k:3*M-1+k
T=np.array([[A(j-k),B(j),C(k)] for j in range(M) for k in range(M)]); n=4*M-1
mask=np.ones((len(T),n)); 
for i,t in enumerate(T): mask[i,t]=0
def f(z):
    x=z.reshape(n,3); a,b,c=x[T[:,0]],x[T[:,1]],x[T[:,2]]
    u=b-a; v=c-a; N=np.cross(u,v); d=(N*a).sum(1); s=np.sign(d); s[s==0]=1
    L=np.sqrt((N**2).sum(1)+1e-12); nn=N/L[:,None]*s[:,None]
    g=x@nn.T-(nn*a).sum(1)            # n x t
    m=.02; h=np.maximum(0,g.T+m)*mask; val=(h**2).sum()
    G=np.zeros_like(x)
    # gradient: dval/dg = 2h ; g=(x_p-a).nn
    H=2*h
    G+=H.T@nn
    w=H@x-H.sum(1)[:,None]*a          # sum H (x_p-a)
    ga=-H.sum(1)[:,None]*nn
    # dnn = s/L (I - nhat nhat^T) dN
    wn=(w-(w*nn).sum(1)[:,None]*nn)*(s/L)[:,None]
    gu=np.cross(v,wn); gv=np.cross(wn,u)
    np.add.at(G,T[:,0],ga-gu-gv); np.add.at(G,T[:,1],gu); np.add.at(G,T[:,2],gv)
    r=(x**2).sum(1)-1; val+=.05*0*(r**2).sum()
    return val,G.ravel()
def exact(x):
    ys=[]
    for t in T:
        a,b,c=[list(map(int,x[p])) for p in t]
        u=[b[i]-a[i] for i in range(3)];v=[c[i]-a[i] for i in range(3)]
        N=[u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]]
        if N==[0,0,0]: return None
        d=sum(N[i]*a[i] for i in range(3)); g=[sum(N[i]*int(x[p][i]) for i in range(3))-d for p in range(n) if p not in t]
        if all(q<0 for q in g): ys.append(N+[-d])
        elif all(q>0 for q in g): ys.append([-q for q in N]+[d])
        else: return None
    return ys
for tr in range(int(sys.argv[3])):
    x=rng.normal(size=(n,3)); x/=np.linalg.norm(x,axis=1)[:,None]
    r=minimize(f,x.ravel(),jac=True,method='L-BFGS-B',options=dict(maxiter=3000))
    if r.fun<1e-3:
        for S in (5,10,20,50,100,1000,10000):
            X=np.rint(r.x.reshape(n,3)*S).astype(int); y=exact(X)
            if y: print(json.dumps(dict(M=M,S=S,tr=tr,pts=X.tolist(),y=y))); sys.exit()
print('none')
