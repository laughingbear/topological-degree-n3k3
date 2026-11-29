import numpy as np, sys, time
from order import deg_poly
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 3)
def basis(k,N):
    t=2*np.pi*np.arange(N)/N
    cols=[np.ones(N)]
    for j in range(1,k+1): cols+= [np.cos(j*t),np.sin(j*t)]
    return np.array(cols).T          # N x (2k+1)
def degA(A,Bm,u):
    C=Bm@A.T
    if np.linalg.norm(C,axis=1).min()<1e-3: return None
    d,marg=deg_poly(C,u); return d
def run(k,secs,N=None):
    N=N or (16*k+1); Bm=basis(k,N); best=0; bestA=None; t0=time.time(); starts=0
    u=rng.normal(size=4)
    while time.time()-t0<secs:
        starts+=1
        A=rng.normal(size=(4,2*k+1))*np.concatenate([[0.3],np.repeat(1.0+rng.random(k)*2*(rng.random(k)<0.5),2)])
        d=degA(A,Bm,u)
        if d is None: continue
        if d<0: A[0]*=-1; d=-d
        step=0.3; stall=0
        while stall<150 and time.time()-t0<secs:
            A2=A+step*rng.normal(size=A.shape)*(rng.random(A.shape)<0.3)
            d2=degA(A2,Bm,u)
            if d2 is not None and d2>=d:
                if d2>d: stall=0
                A,d=A2,d2
            stall+=1
        if d>best: best,bestA=d,A.copy()
    return best,bestA,starts
if __name__=="__main__":
    k=int(sys.argv[1]); secs=float(sys.argv[2])
    best,A,starts=run(k,secs)
    # re-verify with finer sampling and a different u
    chk=[degA(A,basis(k,M),rng.normal(size=4)) for M in (40*k+1,64*k+3)]
    print(f"k={k}: best deg found {best} (recheck {chk}), conjectured max k(k-1)/2={k*(k-1)//2}, starts={starts}")
    np.save(f"trig_best_k{k}.npy",A)
