import itertools,time
from circ import *
from collections import Counter
t0=time.time()
def grid(m,rho,Delta,bet,gam,step=1,sgn=1):
    tt=[F(rho)**(i-m) for i in range(2*m)]; c=[F(rho)**k for k in range(m)]
    b=[F(rho)**(j-Delta) for j in range(m)]
    pos=(tt,b,bet,c,gam)
    return pos,[(j-k+m,j,k) for j in range(m) for k in range(m) if (j-k)%step==0]
out=[]
m=5
fam={'1/(j+1)':[F(1,j+1) for j in range(m)],'10^-j':[F(1,10**j) for j in range(m)],'m-j':[F(m-j) for j in range(m)],'j+1':[F(j+1) for j in range(m)],'10^j':[F(10**j) for j in range(m)]}
for rho in (F(3,2),4,1000):
  for Delta in (F(0),1,2,4):
    if Delta==0: D=0
    for bn in fam:
      for gn in ('1/(j+1)','10^-j','m-j'):
        # half-step offset so that b is never equal to c t
        pos,mem=grid(m,F(rho),0,fam[bn],fam[gn],2)
        tt,b,be,c,ga=pos; b=[x*F(1,3)*F(rho)**(-int(Delta)) if rho>3 else x*F(4,5)*F(rho)**(-int(Delta)) for x in b]; pos=(tt,b,be,c,ga)
        cr=sum(crossing_nf(p,q,pos) for p,q in itertools.combinations(mem,2))
        ci=sum(circle_nf(T,pos) for T in itertools.combinations(mem,3)) if cr==0 else None
        if cr<=3: out.append((float(rho),int(Delta),bn,gn,'members',len(mem),'cross',cr,'circles',ci))
        if time.time()-t0>85: break
for o in out: print(o)
print(time.time()-t0)
