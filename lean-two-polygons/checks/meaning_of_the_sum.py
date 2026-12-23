import numpy as np, itertools, math
rng=np.random.default_rng(1)
def cov(a,b,c,d,z):
  M=np.array([a,b,c,d]).T
  D=np.linalg.det(M)
  if abs(D)<1e-11: return 0
  x=np.linalg.solve(M,z)
  return int(np.sign(D)) if (x>0).all() else 0
def once(C,z):
  V=len(C); return sum(cov(C[i],C[(i+1)%V],C[j],C[(j+1)%V],z) for i in range(V) for j in range(i))
for V,r,s in [(5,2,1),(7,3,2),(9,4,3),(11,5,4),(13,6,5)]:
  t=2*math.pi*np.arange(V)/V
  C=np.stack([np.cos(r*t),np.sin(r*t),np.cos(s*t),np.sin(s*t)],1)
  print(V,[once(C,rng.normal(size=4)) for _ in range(6)],"record",(V-1)*(V-3)//8,"V^2/8",V*V/8)
for V in (6,8,10):
  for _ in range(3):
    C=rng.normal(size=(V,4)); print(V,"random",{once(C,rng.normal(size=4)) for _ in range(8)})
