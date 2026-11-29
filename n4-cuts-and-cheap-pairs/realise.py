import numpy as np, json, sys, itertools
from order import deg_poly, order
def realise(chi,V,tries=40,iters=6000,seed=0):
    rng=np.random.default_rng(seed); S=np.array([k for k,_ in chi]); sg=np.array([v for _,v in chi],float)
    best=None
    for t in range(tries):
        C=rng.normal(size=(V,4)); m=np.zeros_like(C); v=np.zeros_like(C); lr=0.03
        for it in range(iters):
            M=C[S]; det=np.linalg.det(M); viol=sg*det<0.02
            if not (sg*det<=0).any(): return C,0
            if it%500==0: nb=int((sg*det<=0).sum())
            G=np.zeros_like(C)
            if viol.any():
                Mi=np.linalg.inv(M[viol]); g=-(sg[viol]*det[viol])[:,None,None]*np.transpose(Mi,(0,2,1))
                np.add.at(G,S[viol],g)
            m=0.9*m+0.1*G; v=0.999*v+0.001*G*G; C=C-lr*m/(np.sqrt(v)+1e-8)
            C/=np.linalg.norm(C,axis=1)[:,None]
        nb=int((sg*np.linalg.det(C[S])<=0).sum())
        if best is None or nb<best[1]: best=(C,nb)
    return best
if __name__=="__main__":
    d=json.load(open(sys.argv[1])); V=d["V"]; C,nb=realise(d["chi"],V)
    print("wrong signs left:",nb)
    if nb==0:
        print("REALISED. degree (3 random u):",[deg_poly(C)[0] for _ in range(3)],"cuts:",order(C))
        np.save(sys.argv[1].replace(".json",".npy"),C); print(np.round(C*1000).astype(int).tolist())
