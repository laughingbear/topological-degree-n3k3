# choose shares: largest t such that every known rescue costs >= t; rescues found by resc.job
import sys,resc,sat,price,numpy as np,highspy,collections,pickle,time,json
from concurrent.futures import ProcessPoolExecutor
R=resc.R
pi=lambda L:1.5*24/(L*(L+1)*(L+2)*(L+3)*(L+4))
def lp(sets,levels,fix={}):
    h=highspy.Highs(); h.setOptionValue('output_flag',False); ix={}; inf=highspy.kHighsInf
    h.addVar(0,inf); ix['t']=0
    for l in levels:
        for r in R: ix[(l,r)]=h.getNumCol(); h.addVar(0,pi(l) if price.counts(l)[r] else 0)
        c=price.counts(l); d=[(ix[(l,r)],c[r]) for r in R if c[r]]
        h.addRow(-inf,pi(l),len(d),np.array([a for a,b in d],dtype=np.int32),np.array([b for a,b in d],dtype=float))
    for s in sets:
        d=dict(s); k=[ix[x] for x in d]+[0]; v=[float(x) for x in d.values()]+[-1.0]
        h.addRow(0,inf,len(k),np.array(k,dtype=np.int32),np.array(v))
    h.changeColCost(0,1); h.changeObjectiveSense(highspy.ObjSense.kMaximize); h.run(); x=h.getSolution().col_value
    return x[0],{k:x[i] for k,i in ix.items() if k!='t'}
def key(br): return tuple(sorted(collections.Counter((b[0],b[1]) for b in br).items()))
def run(PS,levels,tmax,sets=None,rounds=30):
    sets=sets or {}; t0=time.time()
    with ProcessPoolExecutor(2) as ex:
        for it in range(rounds):
            t,W=lp([k for k in sets],levels) if sets else (0,{(l,r):pi(l)/sum(price.counts(l).values()) for l in levels for r in R})
            # smoothing: tiny uniform part
            new=0; res={}
            for idx,r,dt in ex.map(resc.job,[(P,W,levels,(t*1.5 if sets else None),200) for P in PS]):
                res[idx]=r
                if r[0]=='OK':
                    k=key(r[2])
                    if k not in sets and (not sets or r[1]<t*0.98 or t==0): sets[k]=idx; new+=1
            mn=min([r[1] for r in res.values()])
            print('round',it,'t %.6f'%t,'least rescue %.6f'%mn,'new',new,'%.0fs'%(time.time()-t0),{k:round(v/pi(k[0]),4) for k,v in W.items() if v>1e-9},flush=True)
            pickle.dump((sets,W,res,t),open('shares.pkl','wb'))
            if not new or time.time()-t0>tmax: break
    return t,W,sets,res
if __name__=='__main__':
    PS=[p for p in sat.read(sys.argv[2]) if p.n in map(int,sys.argv[1].split(','))]
    lev=tuple(map(int,sys.argv[3].split(',')))
    t,W,sets,res=run(PS,lev,float(sys.argv[4]))
    print('t',t); 
    for k,i in sets.items(): print(i,k)
    print({i:(r[0],round(r[1],5)) for i,r in res.items()})
