"""C5: phi on cables with transplanted apexes. Compare sum phi(H_m) with m^2 sum phi(H) + C(m,2) sum c(a_k,b_k) (+ swap)."""
import sys, random; sys.path.insert(0,'/home/claude/review83/rev')
from mylib import *
from c6 import phi_def
CC={(-1,-1):1,(1,1):1,(-1,1):0,(1,-1):2}
def test(seed,n,m,mode,L=10**10,R=10**6):
    r=random.Random(seed)
    H=[tuple(r.randint(-R,R) for _ in range(4)) for _ in range(n)]
    q=[tuple(r.randint(-R,R) for _ in range(4)) for _ in range(n)]
    V=lambda i:H[i%n]; Dk=lambda k,y:D4(V(k),q[k%n],V(k+1),y)
    u=[]
    for k in range(n):
        while True:
            c=tuple(r.randint(-R,R) for _ in range(4))
            if mode=='random' or (Dk(k,c)>0 and Dk(k-1,c)>0): u.append(c); break
    Hm=[tuple(L*c+j*d for c,d in zip(H[k],u[k])) for j in range(m) for k in range(n)]
    Q=[tuple(L*c for c in q[e%n]) for e in range(m*n)]
    s0=sum(phi_def(H,k,q[k]) for k in range(n)); cs=sum(CC[ab(H,k,q[k])] for k in range(n))
    sm=sum(phi_def(Hm,e,Q[e]) for e in range(m*n))
    abok=all(ab(Hm,e,Q[e])==ab(H,e%n,q[e%n]) for e in range(m*n))
    pred=m*m*s0+m*(m-1)//2*cs
    return sm,pred,sm-pred,abok
for mode in ('C=0','random'):
    out=[]
    for seed in range(30):
        n=6+seed%4; m=2+seed%3
        try: out.append((n,m)+test(seed,n,m,mode))
        except Degenerate: pass
    print(mode,'(n,m, sum phi(H_m), m^2 sum phi + C(m,2) sum c, difference, (a,b) inherited)')
    print(' differences:',sorted(set(o[4] for o in out)),' min diff',min(o[4] for o in out),' all (a,b) inherited:',all(o[5] for o in out))
    print(' by m:',{m:sorted(set(o[4] for o in out if o[1]==m)) for m in (2,3,4)})
