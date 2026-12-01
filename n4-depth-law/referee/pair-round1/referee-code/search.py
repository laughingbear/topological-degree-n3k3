"""Referee search for S = w_x + w_y - w_xy = 2b  (C1/C3/C4) and, with --hs, for a half-space pair with deg = 2b (C7/C8).
Simulated annealing with restarts on the integer objective S (plateau moves accepted, downhill with Boltzmann prob.).
Usage: search.py V d seconds seed [hs] [seedfile]
 hs: the map is parametrised as C_k=(P_k,-1), C_x=(-X,1), C_y=(-Y,1)  (every strict half-space pair has this form up to
     positive scaling), so {x,y} is a half-space set by construction and deg = S (A2; re-checked directly on every hit).
Every hit is re-verified: 4 further test vectors, then rounded to integers and recomputed in exact integer arithmetic."""
import sys, time, json, numpy as np
from core import *

def subset_eval(V,x,y):
    F=FAC(V); hx=(F==x).any(1); hy=(F==y).any(1); idx=np.where(hx|hy)[0]; G=F[idx]
    mx=(G==x); my=(G==y); inx=mx.any(1); iny=my.any(1)
    def S(C,u):
        M=C[G].transpose(0,2,1)
        try: lam=np.linalg.solve(M,np.broadcast_to(u,(len(G),4))[...,None])[...,0]
        except np.linalg.LinAlgError: return None
        sg=np.sign(np.linalg.det(M)); pos=lam>0
        if np.abs(lam).min()<1e-9: return None
        wx=int((sg*((pos|mx).all(1)&inx)).sum()); wy=int((sg*((pos|my).all(1)&iny)).sum())
        wxy=int((sg*((pos|mx|my).all(1)&inx&iny)).sum())
        return wx,wy,wxy
    return S

def build(Pm,x,y,hs):
    if not hs: return Pm
    C=np.concatenate([Pm,-np.ones((len(Pm),1))],1); C[x]*=-1; C[y]*=-1; return C

def verify(C,x,y,b,hs,rng):
    """independent re-check of a candidate: several u, exact integers; returns dict or None"""
    V=len(C); trip=set(); degs=set()
    for _ in range(4):
        E=Ev(C,rng=rng); trip.add((E.w([x]),E.w([y]),E.w([x,y]))); degs.add(E.deg())
    if len(trip)!=1 or len(degs)!=1: return None
    Ci=[[int(round(v)) for v in row] for row in (C/np.abs(C).max()*10**6)]
    for att in range(20):
        u=[int(v) for v in rng.integers(-10**6,10**6,4)]
        try:
            ex=(exact_w(Ci,[x],u),exact_w(Ci,[y],u),exact_w(Ci,[x,y],u),exact_w(Ci,[],u)); break
        except (ValueError,AssertionError): ex=None
    return dict(V=V,pair=[x,y],b=b,float_triple=list(trip.pop()),float_deg=degs.pop(),exact_triple_deg=ex,C_int=Ci,hs=hs)

def run(V,d,secs,seed,hs=False,init=None,iters=4000,log=None):
    rng=np.random.default_rng(seed); b=bof(V); x,y=d%V,0; Sf=subset_eval(V,x,y)
    t0=time.time(); best_hist={}; hits=[]; restarts=0; k=3 if hs else 4
    while time.time()-t0<secs:
        restarts+=1
        if init is not None and restarts%2==1:
            P=np.array(init[rng.integers(len(init))],float); P=P/np.abs(P).max(); P=P+1e-3*rng.standard_normal(P.shape)
        else:
            P=rng.standard_normal((V,k))
            m=rng.integers(4)
            if m==1: P*=np.exp(rng.standard_normal((V,1)))
            if m==2: P+=rng.standard_normal(k)*rng.uniform(0,3)
            if m==3 and not hs:
                t=np.pi*np.arange(V)/V; s=(-1.0)**np.arange(V)
                P=np.stack([s*np.cos(t),s*np.sin(t),s*np.cos(3*t),s*np.sin(3*t)],1)+0.5*rng.standard_normal((V,4))
        u=rng.standard_normal(4); r=Sf(build(P,x,y,hs),u)
        if r is None: continue
        cur=r[0]+r[1]-r[2]; best=cur; bestP=P.copy()
        T0=rng.choice([0.0,0.15,0.3])
        for it in range(iters):
            T=T0*(1-it/iters)
            Q=P.copy(); kk=rng.integers(V); mv=rng.random()
            if mv<0.08: Q[kk]=rng.standard_normal(k)*np.linalg.norm(P[kk])
            elif mv<0.16:
                j=rng.integers(V); Q[kk]=P[kk]+rng.uniform(-1,1)*(P[j]-P[kk]) if hs else P[kk]+rng.uniform(-1,1)*P[j]
            else: Q[kk]=P[kk]+10**rng.uniform(-3,0)*np.linalg.norm(P[kk])*rng.standard_normal(k)
            r=Sf(build(Q,x,y,hs),u)
            if r is None: continue
            s=r[0]+r[1]-r[2]
            if s>=cur or (T>0 and rng.random()<np.exp((s-cur)/T)):
                P=Q; cur=s
                if cur>best: best=cur; bestP=P.copy()
                if cur>=2*b: break
        best_hist[best]=best_hist.get(best,0)+1
        if best>=2*b:
            v=verify(build(bestP,x,y,hs),x,y,b,hs,rng)
            if v and v['exact_triple_deg'] and v['exact_triple_deg'][0]+v['exact_triple_deg'][1]-v['exact_triple_deg'][2]>=2*b:
                v['P']=bestP.tolist(); hits.append(v)
            else: best_hist['unverified']=best_hist.get('unverified',0)+1
    return dict(V=V,d=d,b=b,hs=hs,seed=seed,restarts=restarts,best=dict(sorted((str(k),v) for k,v in best_hist.items())),nhits=len(hits),hits=hits[:5],seeded=init is not None)

if __name__=="__main__":
    V,d,secs,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4])
    hs='hs' in sys.argv[5:]
    R=run(V,d,secs,seed,hs)
    print(json.dumps({k:v for k,v in R.items() if k!='hits'})); 
    json.dump(R,open(f"out/search_V{V}_d{d}_{'hs' if hs else 'gen'}_s{seed}.json",'w'))
