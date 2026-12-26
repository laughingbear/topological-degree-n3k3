from mpmath import mp, mpf
import random
mp.dps=60; random.seed(1); bad=0
for _ in range(3000):
    mu,rho=sorted([mpf(1)+mpf(random.random())*5 for _ in range(2)])
    A=[(rho**t-1)/(mu**t-1) for t in range(1,60)]; B=[(1-rho**-t)/(1-mu**-t) for t in range(1,60)]
    if any(A[i+1]<=A[i] for i in range(len(A)-1)) or any(B[i+1]>=B[i] for i in range(len(B)-1)): bad+=1
print("monotonicity violations (mp, 60 digits):",bad)
