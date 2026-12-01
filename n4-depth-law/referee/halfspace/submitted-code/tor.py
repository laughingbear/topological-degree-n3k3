import json, math, itertools, sys
import numpy as np
def cyc(V): return np.array([[(-1)**i*c for c in (math.cos(math.pi*i/V),math.sin(math.pi*i/V),math.cos(3*math.pi*i/V),math.sin(3*math.pi*i/V))] for i in range(V)])
def deg(C, rng):
    V=len(C); u=rng.standard_normal(4); d=0
    for i in range(V):
        for j in range(i+2,V):
            if (j+1)%V==i: continue
            M=np.array([C[i],C[(i+1)%V],C[j],C[(j+1)%V]]).T
            lam=np.linalg.solve(M,u)
            if (lam>0).all(): d+= 1 if np.linalg.det(M)>0 else -1
    return d
def wind(P):
    # winding number of closed planar polygon P (n x 2) about 0
    a=np.arctan2(P[:,1],P[:,0]); d=np.diff(np.append(a,a[0])); d=(d+np.pi)%(2*np.pi)-np.pi
    return int(round(d.sum()/(2*np.pi)))
def cr(a,b): return a[0]*b[1]-a[1]*b[0]
def pqJ(C):
    """frame: P1 = coords 0,1 ; P2 = coords 2,3.  returns p (wind in P1), q (wind in P2), Jlt, Jgt"""
    V=len(C); p=wind(C[:,:2]); q=wind(C[:,2:])
    Jlt=0; Jgt=0; n=0
    for i in range(V):
        A=C[i]; B=C[(i+1)%V]-C[i]
        for j in range(V):
            if j==i: continue
            E=C[j]; F=C[(j+1)%V]-C[j]
            # x=A+aB, y=E+cF ; cr(x1,y1)=0, cr(x2,y2)=0 bilinear
            def coef(s):
                return (cr(A[s],E[s]), cr(B[s],E[s]), cr(A[s],F[s]), cr(B[s],F[s]))
            f=coef(slice(0,2)); g=coef(slice(2,4))
            # c = -(f0+f1 a)/(f2+f3 a); g0+g1 a + (g2+g3 a) c =0
            # (g0+g1 a)(f2+f3 a) - (g2+g3 a)(f0+f1 a)=0
            qa=g[1]*f[3]-g[3]*f[1]; qb=g[0]*f[3]+g[1]*f[2]-g[2]*f[1]-g[3]*f[0]; qc=g[0]*f[2]-g[2]*f[0]
            for a in np.roots([qa,qb,qc]):
                if abs(a.imag)>1e-12: continue
                a=a.real
                if not (0<a<1): continue
                c=-(f[0]+f[1]*a)/(f[2]+f[3]*a)
                if not (0<c<1): continue
                x=A+a*B; y=E+c*F
                if x[:2]@y[:2]>=0 or x[2:]@y[2:]>=0: continue
                # torus tangent (theta',phi'): theta=arg in P2, phi=arg in P1
                tx=(cr(x[2:],B[2:]), cr(x[:2],B[:2])); ty=(cr(y[2:],F[2:]), cr(y[:2],F[:2]))
                tx=(tx[0]/(x[2:]@x[2:]), tx[1]/(x[:2]@x[:2])); ty=(ty[0]/(y[2:]@y[2:]), ty[1]/(y[:2]@y[:2]))
                eps=1 if tx[0]*ty[1]-tx[1]*ty[0]>0 else -1
                rx=(x[:2]@x[:2])/(x[2:]@x[2:]); ry=(y[:2]@y[:2])/(y[2:]@y[2:])
                n+=1
                if rx<ry: Jlt+=eps
                else: Jgt+=eps
    return p,q,Jlt,Jgt,n
if __name__=="__main__":
    rng=np.random.default_rng(1)
    maps={k:np.array(v,float) for k,v in json.load(open('maps.json')).items()}
    for V in (9,11,13): maps[f'cyc{V}']=cyc(V)
    for k in range(4): maps[f'rnd{9+k}']=rng.standard_normal((9+k,4))
    for name,C in maps.items():
        d=deg(C,rng); d2=deg(C,rng); assert d==d2
        out=[]
        for t in range(6):
            g=rng.standard_normal((4,4))
            if np.linalg.det(g)<0: g[0]*=-1
            p,q,Jl,Jg,n=pqJ(C@g.T)
            out.append((p,q,Jl,Jg,n))
        print(name,'deg',d,out)
