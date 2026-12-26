import numpy as np
from scipy.optimize import linprog
def margin(lam,c,h,pi,R,T=10,free5=True,ret=False):
    worst=1e9; ys=[]
    for j in range(R):
        own=pi[j]
        E=[c.copy(), h*lam**(-(j+1))]
        rows=[]
        for jj in range(R):
            if jj!=j: e=np.zeros(5); e[pi[jj]]=1; rows.append(e)
        for t in list(range(-T,0))+list(range(1,T+1)):
            v=c*lam**t; rows.append(v/np.abs(v).max())
            v=h*lam**(-(j+1)-t); rows.append(v/np.abs(v).max())
        rows=np.array(rows)
        A_ub=np.hstack([-rows, np.ones((len(rows),1))]); b_ub=np.zeros(len(rows))
        norm=np.ones(5); 
        Aeq=np.vstack([np.hstack([np.array(E),np.zeros((2,1))]), np.r_[np.abs(norm),0][None,:]*0+np.r_[np.ones(4),0,0][None,:] ]); beq=np.array([0,0,1.])
        bounds=[(None,None)]*5+[(None,1)]; bounds[own]=(0,0)
        r=linprog(np.r_[np.zeros(5),-1],A_ub=A_ub,b_ub=b_ub,A_eq=Aeq,b_eq=beq,bounds=bounds,method='highs')
        if r.status!=0: return (-1e9,None) if ret else -1e9
        worst=min(worst,-r.fun); ys.append(r.x[:5])
    return (worst,ys) if ret else worst
if __name__=="__main__":
    rng=np.random.default_rng(2); best=-1e9
    for trial in range(3000):
        x=np.sort(rng.normal(0,1.2,5))
        lam=np.exp(np.array([x[0],x[1],x[3],x[4],x[2]]))
        c=np.ones(5); h=np.exp(rng.normal(0,1.5,5))
        pi=rng.permutation(4)
        m=margin(lam,c,h,pi,4)
        if m>best: best=m; print(trial,m,np.log(lam).round(3),np.log(h).round(2),pi,flush=True)
