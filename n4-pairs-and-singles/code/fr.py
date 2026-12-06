import itertools, numpy as np
def cyc(V): return np.array([[(-1)**i*c for c in (np.cos(np.pi*i/V),np.sin(np.pi*i/V),np.cos(3*np.pi*i/V),np.sin(3*np.pi*i/V))] for i in range(V)])
def facets(V): return [(i,(i+1)%V,j,(j+1)%V) for i in range(V) for j in range(i+2,V) if (j+1)%V!=i]
def deg(C,rng=None,u=None):
    V=len(C); F=facets(V); M=np.array([C[list(G)].T for G in F])
    if u is None: u=(rng or np.random.default_rng(0)).standard_normal(4)
    lam=np.linalg.solve(M,np.broadcast_to(u,(len(F),4))[...,None])[...,0]
    return int((np.sign(np.linalg.det(M))*(lam>0).all(1)).sum())
