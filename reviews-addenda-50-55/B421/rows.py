# numeric stress test of the case with a 3-dim eigenspace: how many j admit w with strict minima at t=0 (c) and u=-j (h)
import numpy as np
rng=np.random.default_rng(5); R=12
def test(gens,trials,name):
    hist={}
    for _ in range(trials):
        A,c,h=gens(); T=range(-R,R+1)
        C=np.array([A(t)@c for t in T]); Hh=np.array([A(t)@h for t in T])
        th=np.linspace(0,2*np.pi,20001); w=np.stack([np.cos(th),np.sin(th)],1)
        fc=w@C.T; z=np.delete(fc,R,1).min(1)>fc[:,R]; 
        fh=w[z]@Hh.T; js=set()
        if len(fh):
            a=fh.argmin(1); a=a[(a>2)&(a<2*R-2)]; js=set((R-a).tolist())
        hist[len(js)]=hist.get(len(js),0)+1
    print(name,'number of rows j -> count',hist)
def dia(sm,sn):
    def g():
        m,n=np.exp(rng.uniform(-1,1,2)); m*=sm;n*=sn
        return (lambda t:np.diag([m**float(t) if sm>0 else (abs(m)**t)*(-1)**t,n**float(t)])),rng.choice([-1,1],2)*np.exp(rng.normal(0,.5,2)),rng.choice([-1,1],2)*np.exp(rng.normal(0,1,2))
    return g
def jor():
    m=np.exp(rng.uniform(-1,1)); return (lambda t:m**float(t)*np.array([[1,t],[0,1.]])),rng.normal(0,1,2),rng.normal(0,1,2)
def j2(): # B t + C mu^t : Jordan (2,1,1)+mu
    m=np.exp(rng.uniform(-1,1)); return (lambda t:np.diag([t,m**float(t)])),rng.normal(0,1,2),rng.normal(0,1,2)
def j3(): # size 3 block: B t + D t(t-1)/2 ; h: general quadratic
    al,be=rng.normal(0,1,2); c=np.array([1.,1.]); 
    return None
test(dia(1,1),1500,'real positive'); test(dia(-1,1),1500,'one negative'); test(jor,1500,'Jordan 2'); test(j2,1500,'(2,1,1)+mu')
hist={}
for _ in range(1500):
    al,be=rng.normal(0,1,2); th=np.linspace(0,2*np.pi,20001); B,D=np.cos(th),np.sin(th); t=np.arange(-R,R+1)[:,None]
    f=B*t+D*t*(t-1)/2; z=np.delete(f,R,0).min(0)>f[R]; q=(al*B+be*D)*t+al*D*t*(t-1)/2; a=q[:,z].argmin(0); a=a[(a>2)&(a<2*R-2)]
    n=len(set(a.tolist())); hist[n]=hist.get(n,0)+1
print('(3,1,1)',hist)
