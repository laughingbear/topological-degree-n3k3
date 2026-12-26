import numpy as np, itertools
from scipy.optimize import linprog
from scipy.optimize import minimize
exec(open('shift4.py').read().split('R=4')[0])
rng=np.random.default_rng(2)
best=-1e9
for trial in range(3000):
    x=np.sort(rng.normal(0,1.2,5))
    lam=np.exp(np.array([x[0],x[1],x[3],x[4],x[2]]))   # coords 0..3 = b's, coord 4 = median
    c=np.ones(5); h=np.exp(rng.normal(0,1.5,5))
    pi=rng.permutation(4)
    m=margin(lam,c,h,pi,4)
    if m>best: best=m; print(trial,m,np.log(lam).round(3),np.log(h).round(2),pi,flush=True)
