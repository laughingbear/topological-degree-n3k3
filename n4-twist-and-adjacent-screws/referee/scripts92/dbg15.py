"""FLOAT exploration: dense sampled torus projections of P(15;1,3) and AP; min torus distance between them."""
import numpy as np, math
def proj_poly(V,r,s,anti=False,N=400):
    pts=[]
    for j in range(V):
        t0=2*math.pi*j/V; t1=2*math.pi*(j+1)/V
        p0=np.array([np.exp(1j*r*t0),np.exp(1j*s*t0)]); p1=np.array([np.exp(1j*r*t1),np.exp(1j*s*t1)])
        for u in np.linspace(0,1,N,endpoint=False):
            q=(1-u)*p0+u*p1
            if anti: q=-q
            pts.append((np.angle(q[0]),np.angle(q[1]), math.log(abs(q[0])/abs(q[1]))))
    return np.array(pts)
import sys
V,r,s=map(int,sys.argv[1:4])
A=proj_poly(V,r,s); B=proj_poly(V,r,s,True)
best=(9,None)
for i in range(0,len(A),3):
    dz=np.angle(np.exp(1j*(B[:,0]-A[i,0]))); dw=np.angle(np.exp(1j*(B[:,1]-A[i,1])))
    dd=np.hypot(dz,dw); k=dd.argmin()
    if dd[k]<best[0]: best=(dd[k],i,k,A[i],B[k])
print(best)
