# degree-d chirotopes on C(V,4) from SAT (random unit fixings for variety), realised by gradient descent, then tabulated.
import sys, itertools, json, numpy as np, random, lib, t2enc
from pysat.solvers import Cadical153
def realise(V,chi,seed,iters=3000,lr=0.03):
    subs=list(itertools.combinations(range(V),4)); idx=np.array(subs)
    rng=np.random.default_rng(seed); C=rng.normal(size=(V,4)); s=np.array([chi[S] for S in subs],float)
    m=np.zeros_like(C); v=np.zeros_like(C)
    for t in range(1,iters+1):
        C/=np.linalg.norm(C,axis=1,keepdims=True)
        M=C[idx]; det=np.linalg.det(M)
        if (s*det).min()>1e-4: return C
        viol=(s*det<0.02)
        Mi=M[viol]; d=det[viol]; ok=np.abs(d)>1e-12
        inv=np.zeros_like(Mi); inv[ok]=np.linalg.inv(Mi[ok])
        cofv=d[:,None,None]*np.transpose(inv,(0,2,1))
        g=np.zeros_like(C); np.add.at(g,idx[viol],-(s[viol])[:,None,None]*cofv)
        m=0.9*m+0.1*g; v=0.999*v+0.001*g*g
        C-=lr*(m/(1-0.9**t))/(np.sqrt(v/(1-0.999**t))+1e-8)
    return None
def sample(V,d,n,seed,nfix=8):
    rnd=random.Random(seed); E,cls=t2enc.build(V,d,0,"none"); out=[]
    keys=list(E.var)
    for it in range(n):
        S=Cadical153(bootstrap_with=E.cl+cls)
        fix=[E.var[k]*rnd.choice((1,-1)) for k in rnd.sample(keys,nfix)]
        if S.solve(assumptions=fix):
            ms=set(S.get_model()); chi={k:(1 if x in ms else -1) for k,x in E.var.items()}
            for sd in range(3):
                C=realise(V,chi,sd)
                if C is not None: out.append(C); break
        S.delete()
    return out
if __name__=="__main__":
    V=int(sys.argv[1]); n=int(sys.argv[2]); fh=open(f"maps_{V}.jsonl","a")
    for d in map(int,sys.argv[3:]):
        L=sample(V,d,n,1000*V+d); rng=np.random.default_rng(d)
        for C in L:
            u=rng.normal(size=4); D,c,P=lib.pairs(C,u)
            assert D==d and lib.deg(C,rng.normal(size=4))==D      # the SAT model fixes the sign: degree +d
            s=1 if D>=0 else -1
            fh.write(json.dumps(dict(V=V,deg=abs(D),c=(s*c).tolist(),P=(s*P).tolist(),C=C.tolist()))+"\n"); fh.flush()
        print("V",V,"deg",d,"realised",len(L),"of",n,flush=True)
