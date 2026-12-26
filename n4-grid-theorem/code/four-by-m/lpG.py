import numpy as np
from numpy.linalg import matrix_power as mp
from scipy.optimize import linprog
def marginG(G,c,h,B,T=12,ret=False):
    # B: list of R eigenvector b's (rows of the grid, in row order j=1..R)
    R=len(B); worst=1e9; ys=[]
    Gi=np.linalg.inv(G)
    Cs={t:(mp(G,t) if t>=0 else mp(Gi,-t))@c for t in range(-T,T+1)}
    Hs={t:(mp(G,t) if t>=0 else mp(Gi,-t))@h for t in range(-T-R-1,T+R+2)}
    for j in range(R):
        E=[B[j],Cs[0],Hs[-(j+1)]]
        rows=[B[jj]/np.abs(B[jj]).max() for jj in range(R) if jj!=j]
        for t in list(range(-T,0))+list(range(1,T+1)):
            v=Cs[t]; rows.append(v/np.abs(v).max())
            v=Hs[-(j+1)-t]; rows.append(v/np.abs(v).max())
        rows=np.array(rows)
        A_ub=np.hstack([-rows,np.ones((len(rows),1))]); b_ub=np.zeros(len(rows))
        # normalization: sum of rows y >= 1 can't be eq; use sum over other b's values =1
        nrm=sum(B[jj]/np.abs(B[jj]).max() for jj in range(R) if jj!=j)
        Aeq=np.vstack([np.hstack([np.array(E),np.zeros((3,1))]), np.r_[nrm,0][None,:]]); beq=np.array([0,0,0,1.])
        r=linprog(np.r_[np.zeros(5),-1],A_ub=A_ub,b_ub=b_ub,A_eq=Aeq,b_eq=beq,bounds=[(None,None)]*5+[(None,1)],method='highs')
        if r.status!=0: return (-1e9,None) if ret else -1e9
        worst=min(worst,-r.fun); ys.append(r.x[:5])
    return (worst,ys) if ret else worst
if __name__=="__main__":
    import sys
    rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0); best=-1e9
    for trial in range(2500):
        l=np.exp(np.sort(rng.normal(0,1.2,4)))
        jb=rng.integers(4)   # which eigenvalue has the Jordan block
        G=np.zeros((5,5)); 
        for i in range(4): G[i,i]=l[i]
        G[4,4]=l[jb]; G[jb,4]=1.0   # e4 generalized: G e4 = l e4 + e_jb
        B=[np.eye(5)[i] for i in rng.permutation(4)]
        c=rng.normal(size=5); h=rng.normal(size=5)
        m=marginG(G,c,h,B)
        if m>best: best=m; print(trial,m,np.log(l).round(3),jb,c.round(2),h.round(2),flush=True)
