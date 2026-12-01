import numpy as np
from scipy.optimize import linprog
from core import *
def pattern(C,y,rng):
    """slot pattern of y at d ~ -C_{y+1} (mod C_y), straight from the definition of the link degree"""
    V=len(C); Cn=C/np.linalg.norm(C,axis=1)[:,None]
    for eps in (1e-6,1e-5,1e-7,1e-4):
        d=-Cn[(y+1)%V]+eps*rng.standard_normal(4)
        E=Ev(Cn,u=d); F=E.F; isy=(F==y); has=isy.any(1); cov=(E.pos|isy).all(1)&has
        pat=[]; cone=0
        for a in np.where(has)[0]:
            if (y+1)%V in set(int(g) for g in F[a]): cone+=int(cov[a])
        for m in range(V-4):
            j=(y+2+m)%V; G={(y-1)%V,y,j,(j+1)%V}
            a=[k for k in np.where(has)[0] if set(int(g) for g in F[k])==G][0]
            pat.append('.' if not cov[a] else '+' if E.sg[a]>0 else '-')
        pat=''.join(pat); s=pat.count('+')-pat.count('-')
        if s==Ev(Cn,rng=rng).w([y]) and E.minlam>1e-9: return pat,s,cone
    return None
def is_halfspace(C,U):
    V=len(C); A=[];bb=[]; Cn=C/np.linalg.norm(C,axis=1)[:,None]
    for k in range(V):
        if k in U: A.append(-Cn[k]); bb.append(-1.0)
        else: A.append(Cn[k]); bb.append(0.0)
    r=linprog(np.zeros(4),A_ub=np.array(A),b_ub=np.array(bb),bounds=[(None,None)]*4,method='highs'); return r.status==0
