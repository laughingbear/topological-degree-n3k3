# quick test: R rows x all columns, shift ansatz, diagonal G with 5 distinct positive eigenvalues
# b_j = e_{pi(j)}, c_k = G^k c, a_i = G^{-i} h, triangle t(j,k) = a_{j-k} b_j c_k, functional y_j G^{-k}
import numpy as np, itertools
from scipy.optimize import linprog
rng=np.random.default_rng(1)
def margin(lam,c,h,pi,R,T=8):
    worst=1e9
    for j in range(R):
        own=pi[j]
        # y >= 0 variables on coords != own, y_own = 0; maximize s s.t. constraints >= s
        A_eq=[c.copy(), h*lam**(-(j+1))]
        for v in A_eq: v[own]=0
        A_eq=np.array(A_eq); b_eq=np.zeros(2)
        rows=[]
        for jj in range(R):
            if jj!=j: e=np.zeros(5); e[pi[jj]]=1; rows.append(e)
        for t in list(range(-T,0))+list(range(1,T+1)):
            v=c*lam**t; rows.append(v/np.abs(v).max())
            v=h*lam**(-(j+1)-t); rows.append(v/np.abs(v).max())
        rows=np.array(rows); rows[:,own]=0
        # variables y(5), s ; maximize s: min -s ; rows@y - s >= 0 ; sum y = 1
        n=5
        A_ub=np.hstack([-rows, np.ones((len(rows),1))]); b_ub=np.zeros(len(rows))
        Aeq=np.vstack([np.hstack([A_eq,np.zeros((2,1))]), np.hstack([np.ones((1,5)),[[0]]])]); beq=np.array([0,0,1.])
        bounds=[(0,None)]*5+[(None,1)]; bounds[own]=(0,0)
        r=linprog(np.r_[np.zeros(5),-1],A_ub=A_ub,b_ub=b_ub,A_eq=Aeq,b_eq=beq,bounds=bounds,method='highs')
        if r.status!=0: return -1e9
        worst=min(worst,-r.fun)
    return worst
R=4
best=-1e9
for trial in range(4000):
    lam=np.sort(np.exp(rng.normal(0,1.5,5)))
    c=rng.normal(size=5); h=rng.normal(size=5)
    pi=rng.permutation(5)[:R]
    m=margin(lam,c,h,pi,R)
    if m>best: best=m; print(trial,m,lam.round(3),c.round(2),h.round(2),pi,flush=True)
