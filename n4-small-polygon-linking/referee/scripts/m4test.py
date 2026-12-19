import numpy as np, sys, time
sys.path.insert(0,'.')
from fanint import *
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
N=int(sys.argv[2]) if len(sys.argv)>2 else 300
trials=int(sys.argv[3]) if len(sys.argv)>3 else 50
R=1000
def quad(kind):
    if kind=='rand': return rng.integers(-R,R,(4,3))
    if kind=='flat':
        A=rng.integers(-R,R,(4,3)); A[:,2]=rng.integers(-5,5,4); return A
    if kind=='thin':  # near a segment
        base=rng.integers(-R,R,3); d=rng.integers(-R,R,3)
        return np.array([base+ (t*d)//4 + rng.integers(-20,20,3) for t in range(4)])
    if kind=='skew': # regular-ish skew quad
        s=R//2; return np.array([[s,0,s//3],[0,s,-s//3],[-s,0,s//3],[0,-s,-s//3]])+rng.integers(-30,30,(4,3))
def points(A,kind):
    if kind=='box': return rng.integers(-2*R,2*R,(N,3))
    if kind=='nearA':  # near A's edges/faces
        out=[]
        for _ in range(N):
            i=rng.integers(4); j=rng.integers(4); t=rng.random(); s=rng.random()
            p=A[i]*(1-t)+A[j]*t; q=A[(i+2)%4]
            x=p*(1-s*0.3)+q*s*0.3 + rng.normal(0,R*0.15,3)
            out.append(np.round(x).astype(np.int64))
        return np.array(out)
    if kind=='mix':
        return np.concatenate([points(A,'box')[:N//2],points(A,'nearA')[:N-N//2]])
tot_cyc=0; best={}
t0=time.time()
for tr in range(trials):
    qk=['rand','flat','thin','skew'][tr%4]; pk=['box','nearA','mix'][(tr//4)%3]
    A=quad(qk); V=points(A,pk)
    W,deg=fanW(A,V)
    c1=has_cycle(W==1); c2=has_cycle(W==-1)
    if c1 or c2:
        tot_cyc+=1; print('CYCLE FOUND',qk,pk,deg,find_cycle(W==1) if c1 else find_cycle(W==-1)); np.save(f'cyc_{tr}.npy',{'A':A,'V':V})
    if tr<12:
        mp=maxplus_diag(np.abs(W)*0+W,10); mn=maxplus_diag(-W,10)
        for k in mp: best[k]=max(best.get(k,-99),mp[k],mn[k])
print('trials',trials,'N',N,'cycles (lk=n walks)',tot_cyc,'best per-length (closed walks, first 12 trials)',best,'time',round(time.time()-t0,1))
