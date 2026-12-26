import numpy as np, math
rng=np.random.default_rng(5)
def smp(n,seed):
    return np.random.default_rng(seed).normal(size=(n,4))
def f(U,H):
    s=H@U.T>0;k=s.sum(1);mu=(k!=2).mean();m04=((k==0)|(k==4)).mean()
    r=[((k==2)&(s[:,0]==s[:,j])).mean() for j in(1,2,3)]
    return min(r)/max(mu,1e-9),mu,m04,r
H=smp(20000,1);HF=smp(1000000,2);best=[]
gap=0
for run in range(150):
    U=rng.normal(size=(4,4))
    if run%3==1: U=np.array([[1,0,0,0],[-1,0,0,0],[1,0,0,0],[-1,0,0,0]])+10**rng.uniform(-2,0)*rng.normal(size=(4,4))
    U/=np.linalg.norm(U,axis=1)[:,None];v=f(U,H)[0];s=.5
    for it in range(350):
        W=U+s*rng.normal(size=(4,4));W/=np.linalg.norm(W,axis=1)[:,None];w=f(W,H)[0]
        if w>v:U,v=W,w
        else:s=max(s*.98,.01)
    best.append((v,U))
best.sort(key=lambda x:-x[0]);out=[]
for v,U in best[:12]:
    q=f(U,HF);same=lambda i,j:1-math.acos(np.clip(U[i]@U[j],-1,1))/math.pi
    for j,(c,d) in zip((1,2,3),((2,3),(1,3),(1,2))):gap=max(gap,abs(same(0,j)+same(c,d)-q[1]-q[2]-2*q[3][j-1]))
    out.append((round(q[0],4),round(q[1],4),round((q[1]+q[2]+2*min(q[3]))/q[1],4),round(np.linalg.det(U),4)))
print(out,'gap(i)',gap)
a=1-math.acos(-1/3)/math.pi;r=1-2*a;mu=1-3*r;print('regular r,mu,ratio,turn',r,mu,r/mu,2*a/mu)
Phi=lambda x:.5*(1+math.erf(x/2**.5))
print('const',4/math.pi*.03*4,2*Phi(.5)-1,4*(2-2*Phi(3)),1-2*.383-.0108,.4*math.sqrt(2/math.pi)/(.25*.22),'log10 C',math.log10(5.9*math.sqrt(2*math.pi))+102**2/2/math.log(10))
rows='''12 39 36 25 2 -8 78 39 0 78 78
18 85 70 47 4 -12 105 77 8 130 170
24 147 112 69 3 -19 124 126 18 174 294
30 225 162 62 6 -22 196 198 22 279 450
36 319 220 83 6 -28 284 286 26 377 638
24 252 195 0 10 -12 47 84 36 97 504
30 405 251 0 8 -20 70 111 45 171 810
34 527 289 0 6 -26 86 131 51 202 1054
36 594 270 0 4 -30 90 126 36 135 1188
48 1080 360 0 4 -42 120 168 48 198 2160'''
for l in rows.split('\n'):
    V,F,b,cy,m,x,T,N,Hh,fl,tot=map(int,l.split())
    assert tot==2*F and T<=fl<=2*N and N<=2*T+4*Hh and N<=F and T<=2*F and b<=V+F and Hh<=b and 8*Hh<=6*F
    # degree-sum feasibility: deg-4 edges E-beta, H_8 edges >=8, remaining >=3
    lo=4*(V+F-b)+8*Hh+3*(b-Hh)
    print(V,'minR',m-x-V+2,'T/F',round(T/F,3),'cyc%',round(cy/3,1),'fl%',round(100*fl/tot,1),'T/V',T/V,'degsum lower',lo,'<=',6*F,lo<=6*F,'T/V^2',round(T/V**2,3),'N/V^2',round(N/V**2,3))
