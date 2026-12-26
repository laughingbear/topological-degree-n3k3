import numpy as np
from scipy.optimize import linprog
def feas(eqs, ineqs, dim):
    """max delta s.t. z.e=0 (eqs), z.v>=delta for normalized v (ineqs), -1<=z<=1. return delta"""
    n=dim+1
    A_ub=[];b_ub=[]
    for v in ineqs:
        v=np.asarray(v,float); nv=np.linalg.norm(v)
        if nv==0: return -1.0   # a zero vector can never be >0
        A_ub.append(np.r_[-v/nv,1.0]); b_ub.append(0.0)
    A_eq=[np.r_[np.asarray(e,float)/max(np.linalg.norm(e),1e-300),0.0] for e in eqs] or None
    b_eq=[0.0]*len(eqs) if eqs else None
    res=linprog(np.r_[np.zeros(dim),-1.0],A_ub=np.array(A_ub),b_ub=b_ub,A_eq=np.array(A_eq) if A_eq else None,b_eq=b_eq,
                bounds=[(-1,1)]*dim+[(None,1)],method="highs")
    return -res.fun if res.status==0 else -1.0
def mpow(G,t):
    return np.linalg.matrix_power(G,t) if t>=0 else np.linalg.matrix_power(np.linalg.inv(G),-t)
