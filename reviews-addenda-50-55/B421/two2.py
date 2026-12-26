import numpy as np, sys, time
from scipy.optimize import minimize
from search_two import two, exact, margin
rng=np.random.default_rng(int(sys.argv[1])); t0=time.time(); R=3
# x: logmu,lognu, V(4x5), Y(6x5), t
def ev(x):
    d=np.array([1,1,1,np.exp(-x[0]),np.exp(x[1])]); V=x[2:22].reshape(4,5); Y=x[22:52].reshape(6,5)
    E=[];S=[]
    for j in range(3):
        for k in range(2):
            y=Y[2*j+k]; E.append(y[j]); S+= [y[i] for i in range(3) if i!=j]
            for cl in range(2):
                for n in range(-R,R+1):
                    v=y@(V[cl]*d**n); (E if (cl==k and n==0) else S).append(v)
            i0=j-k
            for cl in range(2):
                for n in range(-R-1,R+1):
                    v=y@(V[2+cl]*d**(-n)); (E if 2*n+cl==i0 else S).append(v)
    return np.array(E),np.array(S)
best=-9
while time.time()-t0<float(sys.argv[2]):
    x0=np.concatenate([rng.uniform(.3,1.5,2),rng.normal(0,1,50),[-1]])
    x0[2:22].reshape(4,5)[:,3:]=abs(x0[2:22].reshape(4,5)[:,3:]); x0[22:52]=abs(x0[22:52])
    bd=[(.1,2)]*2+[(-3,3)]*50+[(-9,1)]
    r=minimize(lambda x:-x[-1],x0,method='SLSQP',bounds=bd,constraints=[dict(type='eq',fun=lambda x:ev(x)[0]),dict(type='ineq',fun=lambda x:ev(x)[1]-x[-1])],options=dict(maxiter=250))
    if np.max(abs(ev(r.x)[0]))<1e-6 and r.x[-1]>best:
        best=r.x[-1]; print('t',best,flush=True)
        if best>1e-3:
            z=np.concatenate([[-(r.x[0]-.02),r.x[1]-.02],r.x[2:22]]); z[0]=abs(z[0])
            e=[exact(*two(z,m,True)) for m in(2,6,10,20,30)]; print('exact',e,[round(float(q),4) for q in z],flush=True)
            if all(a==b for a,b in e): break
print('done best',best)
