import sys; sys.path.insert(0,'/home/claude/review90/rev')
import lkw, numpy as np
from lkw import screw, safe, lk, x
rng=np.random.default_rng(7)
def pert_vals(P,f,k=6,eta=1e-6):
    out=[]
    for _ in range(k):
        Pp=lkw.perturbed(P,eta,rng); out.append(safe(f,Pp))
    return out
print('V | x(M) | lk(M,AH) lk(M,AQ) | x(H) x(Q) | perturbed x ; perturbed (lkH+lkQ) ; perturbed sigma')
for V in range(3,41):
    M=screw(V,1,2); d=lkw.parts(M) if V%2==0 else {'x':safe(x,M)}
    px=pert_vals(M,lkw.x)
    line=f"{V:3d} | x={d['x']} "
    if V%2==0:
        line+=f"| lkH={d['lkH']} lkQ={d['lkQ']} | xH={d['xH']} xQ={d['xQ']} "
        line+=f"| px={sorted(set(px))} px2={sorted(set(pert_vals(M,lkw.x2)))} psig={sorted(set(pert_vals(M,lkw.sigma)))}"
    else: line+=f"| px={sorted(set(px))}"
    print(line,flush=True)
print('record screws R_V and twists (sign convention check)')
for V in (10,12,14,16,18,20,24):
    R=screw(V,V//2-1,V//2-2); Rs=R.twist()
    Mc=screw(V,-1,-2)
    print(V,'x(R)=',safe(x,R),'x(R*)=',safe(x,Rs),'x2(R*)=',safe(lkw.x2,Rs),'x(conjM)=',safe(x,Mc),'x2(conjM)=',safe(lkw.x2,Mc),
          'R* == conjM vertexwise:',np.allclose(Rs.X,Mc.X), 'pert x(R):',sorted(set(pert_vals(R,lkw.x,3))),'pert x2(R):',sorted(set(pert_vals(R,lkw.x2,3))))
