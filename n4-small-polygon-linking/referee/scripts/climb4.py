import numpy as np, sys, time, json; sys.path.insert(0,'.')
from fanint import orient
def lkfan(A,B):
    # exact signed intersection sum of closed B with fan from A[0]; also returns degenerate flag
    P=B; Q=np.roll(B,-1,axis=0); tot=0; deg=False
    for t in range(1,len(A)-1):
        a,b,c=A[0],A[t],A[t+1]
        oP=orient(a,b,c,P); oQ=orient(a,b,c,Q)
        o1=orient(P,Q,a,b); o2=orient(P,Q,b,c); o3=orient(P,Q,c,a)
        cr=np.sign(oP)*np.sign(oQ)<0
        same=((o1>0)&(o2>0)&(o3>0))|((o1<0)&(o2<0)&(o3<0))
        if np.any(oP==0) or np.any(cr&((o1==0)|(o2==0)|(o3==0))): deg=True
        tot+=int(np.sum(np.where(cr&same,np.sign(oQ),0)))
    return tot,deg
def climb(m,n,seed,iters,init=None):
    rng=np.random.default_rng(seed); R=1000
    if init is None:
        A=rng.integers(-R,R,(m,3)); B=rng.integers(-2*R,2*R,(n,3))
    else: A,B=init
    cur,_=lkfan(A,B); cur=abs(cur); best=cur
    for it in range(iters):
        A2=A.copy(); B2=B.copy()
        sc=int(rng.choice([5,50,400]))
        if rng.random()<0.3: i=rng.integers(m); A2[i]+=rng.integers(-sc,sc+1,3)
        else: j=rng.integers(n); B2[j]+=rng.integers(-sc,sc+1,3)
        v,deg=lkfan(A2,B2)
        if deg: continue
        v=abs(v)
        if v>=cur: A,B,cur=A2,B2,v
        if cur>best: best=cur
        if best>=n: return best,A,B
    return best,A,B
if __name__=='__main__':
    m=int(sys.argv[1]); budget=float(sys.argv[2]); seed0=int(sys.argv[3])
    t0=time.time(); res={}
    s=seed0
    while time.time()-t0<budget:
        for n in range(3,11):
            b,A,B=climb(m,n,s,3000); s+=1
            res[n]=max(res.get(n,-1),b)
            if b>=n and m==4: print('VIOLATION?',n,A.tolist(),B.tolist(),flush=True); json.dump({'A':A.tolist(),'B':B.tolist()},open(f'viol_{n}_{s}.json','w'))
    print('m',m,'climbs',s-seed0,'best |lk| per n',res,flush=True)
