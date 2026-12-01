import itertools, json, collections, sys, numpy as np
from scipy.optimize import linprog
from fr import facets, cyc
rng=np.random.default_rng(12)
def tools(C):
    C=C/np.linalg.norm(C,axis=1)[:,None]; V=len(C); F=facets(V); Fs=[frozenset(G) for G in F]
    Minv=np.array([np.linalg.inv(C[list(G)].T) for G in F]); S=np.array([np.sign(np.linalg.det(C[list(G)].T)) for G in F]).astype(int)
    def n0(u,mask=None):
        ins=(np.einsum('fij,j->fi',Minv,u)>0).all(1)
        if mask is not None: ins&=mask
        return int((S*ins).sum())
    d=n0(rng.standard_normal(4)); sg=1 if d>=0 else -1
    def w(T):
        mask=np.array([set(T)<=G for G in Fs]); return sg*n0(C[list(T)].sum(0)+1e-5*rng.standard_normal(4),mask)
    def halfspace(U):
        A=[]; bb=[]
        for k in range(V):
            if k in U: A.append(-C[k]); bb.append(-1.0)
            else: A.append(C[k]); bb.append(0.0)
        r=linprog(np.zeros(4),A_ub=np.array(A),b_ub=np.array(bb),bounds=[(-1e3,1e3)]*4,method='highs'); return r.status==0
    return C,V,abs(d),w,halfspace,sg,F,S
