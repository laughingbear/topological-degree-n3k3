import numpy as np
rng=np.random.default_rng(3); bad=0
for _ in range(20000):
    mu,rho=sorted(rng.uniform(1.0001,6,2))
    t=np.arange(1,60.)
    A=(rho**t-1)/(mu**t-1); B=(1-rho**-t)/(1-mu**-t)
    if np.any(np.diff(A)<=0) or np.any(np.diff(B)>=0): bad+=1
print("monotonicity violations:",bad)
# window necessity checks by brute force on t in [-60,60]
def ok(F): return np.all(F>0)
t=np.r_[np.arange(-60,0),np.arange(1,61)].astype(float)
viol=0
for _ in range(20000):
    mu,rho=rng.uniform(.2,.99),rng.uniform(1.01,5); a,b=np.exp(rng.normal(size=2))
    L=(1-mu)/(rho-1); inw = L<b/a<L*rho/mu
    if ok(a*(mu**t-1)+b*(rho**t-1))!=inw: viol+=1
print("mu<1<rho window iff violations:",viol)
viol=0
for _ in range(20000):
    mu,rho=sorted(rng.uniform(1.01,5,2)); a=-np.exp(rng.normal()); b=np.exp(rng.normal())
    Rr=-a/b; inw=(mu/rho)*(rho-1)/(mu-1)<Rr<(rho-1)/(mu-1)
    if ok(a*(mu**t-1)+b*(rho**t-1))!=inw: viol+=1
print("1<mu<rho window iff violations:",viol)
viol=0
for _ in range(20000):
    mu=rng.uniform(1.01,5); X=rng.uniform(-1,5)
    inw=1/(mu-1)<X<mu/(mu-1)
    if ok(mu**t*(t-X)+X)!=inw: viol+=1
print("Jordan window iff violations:",viol)
# (2,1,1)+mu: f=Bt+C(mu^t-1), mu>1
viol=0
for _ in range(20000):
    mu=rng.uniform(1.01,5); B=-np.exp(rng.normal()); C=np.exp(rng.normal())
    inw=1/(mu-1)<C/abs(B)<mu/(mu-1)
    if ok(B*t+C*(mu**t-1))!=inw: viol+=1
print("(2,1,1)+mu window iff violations:",viol)
# (3,1,1): A t^2 + B t >0 iff A>|B|
viol=0
for _ in range(20000):
    A,B=rng.normal(size=2)
    if ok(A*t*t+B*t)!=(A>abs(B)): viol+=1
print("(3,1,1) quadratic violations:",viol)
