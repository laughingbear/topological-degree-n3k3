import numpy as np, sys, time
from lab import cyclic
from order import deg_poly, order
rng=np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 1)
V0=int(sys.argv[1]); V=int(sys.argv[2]); secs=float(sys.argv[3])
C=cyclic(V0); cap=order(C)
# subdivide random edges until V vertices (new vertex = slightly perturbed point of the edge)
C=list(C)
while len(C)<V:
    i=rng.integers(len(C)); a=C[i]; b=C[(i+1)%len(C)]; s=0.3+0.4*rng.random()
    for _ in range(2000):
        new=s*a+(1-s)*b+1e-3*rng.normal(size=4)
        T=np.array(C[:i+1]+[new]+C[i+1:])
        if order(T)<=cap: break
    else: raise SystemExit("no admissible insertion")
    C.insert(i+1,new)
C=np.array(C); C/=np.linalg.norm(C,axis=1)[:,None]
u=rng.normal(size=4); d,_=deg_poly(C,u); sgn=1 if d>=0 else -1; d=abs(d)
print(f"start: V={V} deg={d} order={order(C)} cap={cap} conj bound={(cap//2)*(cap//2-1)//2}")
t0=time.time(); top=d; acc=0; tried=0
while time.time()-t0<secs:
    C2=C+rng.choice([0.03,0.1,0.3])*rng.normal(size=C.shape)*(rng.random((V,1))<0.3)
    C2/=np.linalg.norm(C2,axis=1)[:,None]
    d2=sgn*deg_poly(C2,u)[0]; tried+=1
    if d2>=d-(rng.random()<0.03) and order(C2)<=cap:
        C,d=C2,d2; acc+=1
        if d>top: top=d; print("  new top",top, "order",order(C)); np.save(f"ordclimb_V{V}_top{top}.npy",C)
print(f"V={V} cap={cap}: highest deg with order<=cap: {top}  (accepted {acc} of {tried})")
