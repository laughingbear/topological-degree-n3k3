# same sign model, relations added only when violated
import numpy as np, itertools, sys, time
from omsat import *
def tables(n,r):
    idx=-np.ones((n,)*r,dtype=np.int32); 
    combos=list(itertools.combinations(range(n),r))
    for i,c in enumerate(combos):
        idx[c]=i+1
    return idx,combos
def relations(n,r):
    # arrays: six (var, sign) columns
    combos={c:i+1 for i,c in enumerate(itertools.combinations(range(n),r))}
    base=np.array(list(itertools.combinations(range(n),r+2)),dtype=np.int16)
    out=[]
    for Xp in itertools.combinations(range(r+2),r-2):
        R=[x for x in range(r+2) if x not in Xp]
        col=[]
        for (p,q) in ((0,1),(2,3),(0,2),(1,3),(0,3),(1,2)):
            t=list(Xp)+[R[p],R[q]]; sg=perm_sign(t); st=sorted(t)
            # rank of combination
            c=base[:,st].astype(np.int64)
            col.append((c,sg))
        out.append(col)
    # rank via mixed table
    mul=np.array([n**k for k in range(r)][::-1],dtype=np.int64)
    keys=np.array([sum(int(x)*int(m) for x,m in zip(c,mul)) for c in combos],dtype=np.int64)
    # combos in lexicographic order => keys sorted
    V=[];S=[]
    for col in out:
        v=np.stack([np.searchsorted(keys,(c*mul).sum(1))+1 for c,_ in col],1).astype(np.int32)
        V.append(v); S.append(np.tile(np.array([s for _,s in col],dtype=np.int8),(len(v),1)))
    return combos,np.concatenate(V),np.concatenate(S)
def lazy(n,F,r,limit=300,batch=8000,verbose=True,name='cadical153',extra=None,drop=None):
    var,RV,RS=relations(n,r)
    o=orient(F) if drop is None else drop; fixed={}
    for f,s in o.items():
        if r==4: fixed[var[f]]=s
        else:
            for p in range(n):
                if p in f: continue
                t=f+(p,); sg=perm_sign(t)*s; v=var[tuple(sorted(t))]
                if fixed.get(v,sg)!=sg: return 'conflict',None
                fixed[v]=sg
    S=Solver(name=name); S.append_formula([[v*s] for v,s in fixed.items()])
    if extra: S.append_formula(extra(var))
    t0=time.time(); it=0; nadd=0; val=np.zeros(len(var)+1,dtype=np.int8); rng=np.random.default_rng(1)
    while True:
        it+=1; res=S.solve()
        if verbose and it%5==1: print('  it',it,res,nadd,round(time.time()-t0),flush=True)
        if not res: return False,dict(it=it,clauses=nadd,sec=round(time.time()-t0))
        md=np.sign(np.array(S.get_model()[:len(var)])); val[1:len(md)+1]=md; val[1:][val[1:]==0]=1
        W=val[RV]*RS
        p=W[:,0]*W[:,1]; q=-W[:,2]*W[:,3]; u=W[:,4]*W[:,5]
        bad=np.nonzero((p==q)&(q==u))[0]
        if len(bad)==0: return True,dict(it=it,clauses=nadd,sec=round(time.time()-t0)),val.copy()
        if time.time()-t0>limit: return None,dict(it=it,clauses=nadd,bad=len(bad))
        if len(bad)>batch: bad=rng.choice(bad,batch,replace=False)
        for tgt in (1,-1):
            for x,y,z in itertools.product((1,-1),repeat=3):
                w=np.array((x,x*tgt,y,-y*tgt,z,z*tgt),dtype=np.int32)
                lits=(-RV[bad]*RS[bad]*w).tolist()
                S.append_formula(lits); nadd+=len(lits)
if __name__=='__main__':
    m,r,fl=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
    K=build(m,None if fl=='none' else fl); n,F=ints(K)
    out=lazy(n,F,r,limit=int(sys.argv[4])); print(m,r,fl,n,out[:2],flush=True)
