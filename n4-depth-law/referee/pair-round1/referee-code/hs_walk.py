"""Second, independent attack on C7/C8 (and on the open distance-2 case): start from maps with S=2b for the pair (0,d)
(no half-space), and walk inside the set {S = 2b} trying to turn {x,y} into a half-space set.
Violation measure (continuous): t* = max t  s.t.  l.c_x >= 1, l.c_y >= 1, l.c_k <= -t (k != x,y), |l_i| <= 100, rows c normalised.
{x,y} is a strict half-space set (for some l in the box) iff t* > 0.   Usage: hs_walk.py V d seconds seed [target]
With a target S != 2b (CONTROL, e.g. 2b-1) the seeds are produced by a short climb to S = target and the walk stays in {S = target}."""
import sys, json, glob, time, numpy as np
from scipy.optimize import linprog
from core import *
from search import subset_eval, verify
V,d,secs,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); TG=int(sys.argv[5]) if len(sys.argv)>5 else None; rng=np.random.default_rng(seed); b=bof(V); x,y=d,0
Sf=subset_eval(V,x,y)
TGT=2*b if TG is None else TG
def tstar(C):
    Cn=C/np.linalg.norm(C,axis=1)[:,None]; A=[];bb=[]
    for k in range(V):
        if k in (x,y): A.append(np.append(-Cn[k],0)); bb.append(-1.0)
        else: A.append(np.append(Cn[k],1)); bb.append(0.0)
    r=linprog([0,0,0,0,-1],A_ub=np.array(A),b_ub=bb,bounds=[(-100,100)]*4+[(None,None)],method='highs')
    return -r.fun if r.status==0 else -1e9
seeds=[]
for fn in glob.glob(f'out/search_V{V}_d{d}_gen_s*.json'):
    for h in json.load(open(fn))['hits']: seeds.append(np.array(h['P']))
for fn in glob.glob(PKG+'/data/found*.json'):
    for Ci,U in json.load(open(fn)):
        C=np.array(Ci,float)
        if len(C)==V and cdist(U[0],U[1],V)==d:
            sh=U[0] if (U[1]-U[0])%V==d else U[1]; C=np.roll(C,-sh,axis=0)   # cyclic relabelling so that the pair is (0,d)
            r=Sf(C,rng.standard_normal(4)); s=r[0]+r[1]-r[2]
            if s==-2*b: C=C*np.array([1,1,1,-1.0])
            seeds.append(C)
if TG is not None:
    seeds=[]; tg0=time.time()
    while len(seeds)<20 and time.time()-tg0<secs/3:
        C=rng.standard_normal((V,4)); u=rng.standard_normal(4); r=Sf(C,u)
        if r is None: continue
        cur=r[0]+r[1]-r[2]
        for it in range(3000):
            if cur==TGT: break
            Q=C.copy(); k=rng.integers(V); Q[k]+=10**rng.uniform(-3,0)*np.linalg.norm(C[k])*rng.standard_normal(4); r=Sf(Q,u)
            if r is None: continue
            s_=r[0]+r[1]-r[2]
            if cur<=s_<=TGT: C,cur=Q,s_
        if cur==TGT: seeds.append(C)
res=[]; t0=time.time(); runs=0
while time.time()-t0<secs and seeds:
    C=seeds[runs%len(seeds)].copy(); C=C/np.linalg.norm(C,axis=1)[:,None]; runs+=1
    u=rng.standard_normal(4); r=Sf(C,u)
    if r is None or r[0]+r[1]-r[2]!=TGT: continue
    cur=tstar(C); start=cur
    for it in range(1500):
        Q=C.copy(); k=rng.integers(V); Q[k]+=10**rng.uniform(-3,-0.3)*rng.standard_normal(4); Q[k]/=np.linalg.norm(Q[k])
        r=Sf(Q,u)
        if r is None or r[0]+r[1]-r[2]!=TGT: continue
        t=tstar(Q)
        if t>=cur: C,cur=Q,t
        if cur>1e-6: break
    ver=None
    if cur>1e-6: ver=verify(C,x,y,b,False,rng); ver['tstar']=cur
    res.append((start,cur,ver))
st=np.array([[a,c] for a,c,_ in res])
out=dict(V=V,d=d,b=b,target_S=TGT,control=TG is not None,seeds=len(seeds),walks=len(res),tstar_start_median=float(np.median(st[:,0])) if len(res) else None,
         tstar_best=float(st[:,1].max()) if len(res) else None,tstar_end_median=float(np.median(st[:,1])) if len(res) else None,
         halfspace_reached=sum(1 for r in res if r[2] is not None),examples=[r[2] for r in res if r[2] is not None][:3])
print(json.dumps({k:v for k,v in out.items() if k!='examples'})); json.dump(out,open(f'out/hswalk_V{V}_d{d}_T{TGT}_s{seed}.json','w'))
