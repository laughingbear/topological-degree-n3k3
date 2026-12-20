import sys, random, math
sys.path.insert(0,'/home/claude/review78/rev')
from mylib import *
from c1_tests import tipdata
rng=random.Random(7)
def torus(n,rng,M=10**6):
    p=(n-1)//2; q=(n-3)//2
    return [tuple(int(M*f(c*2*math.pi*j/n))+rng.randint(-3,3) for f,c in ((math.cos,p),(math.sin,p),(math.cos,q),(math.sin,q))) for j in range(n)]
worst=-9; cnt=0; fails=0
for it in range(60):
    n=rng.choice([7,9,11,13,15,10,12])
    H=torus(n,rng) if (it%2==0 and n%2) else [rvec(rng) for _ in range(n)]
    for k in range(n):
        vk,vk1=H[k],H[(k+1)%n]
        for tr in range(150):
            mode=tr%3
            if mode==0: q=rvec(rng)
            elif mode==1:  # near -h_k interior, off the circle
                a,b=rng.random(),rng.random(); e=rng.choice([1e-3,1e-2,1e-1])
                q=tuple(int(-a*x-b*y+e*z) for x,y,z in zip(vk,vk1,rvec(rng)))
            else:  # near a vertex of -H elsewhere
                l=rng.randrange(n); e=rng.choice([1e-3,1e-2,1e-1])
                q=tuple(int(-x+e*z) for x,z in zip(H[l],rvec(rng)))
            try: s,p,nc,_=tipdata(H,k,q)
            except Degen: continue
            cnt+=1; worst=max(worst,abs(s)-p)
            if abs(s)>p+1: fails+=1
print('tip-apex samples',cnt,'max(|sigma|-psi)=',worst,'violations of |sigma|<=psi+1:',fails)
