import sys,math,random,json; sys.path.insert(0,'/home/claude/review89/rev')
from core89 import *
def screw(V,a,b,M,eps,seed):
    r=random.Random(seed)
    return [tuple(int(round(M*c))+r.randint(-eps,eps) for c in (math.cos(2*math.pi*a*j/V),math.sin(2*math.pi*a*j/V),math.cos(2*math.pi*b*j/V),math.sin(2*math.pi*b*j/V))) for j in range(1,V+1)]
import itertools
cfg=[(10**9,10**3,1),(10**9,10**3,2),(10**9,10**3,3),(10**12,10**3,4),(10**6,30,5)]
for V in range(8,41,2):
    rows=[]
    for M,eps,seed in cfg:
        G=screw(V,V//2-1,V//2-2,M,eps,seed); S=twist(G)
        try:
            row=dict(x=x_(G),x2=x2_(G),xs=x_(S),x2s=x2_(S),sigma=sigma_(G))
        except Deg as e: row=dict(err=str(e))
        A,B=AB_(G); As,Bs=AB_(S); be=beta_(G)
        row.update(b=sum(B)/2,b_s=sum(Bs)/2,sumA=sum(A),sumbeta=sum(be),maxAs=max(As))
        rows.append(row)
    keys=rows[0].keys()
    var={k:sorted(set(str(r.get(k)) for r in rows)) for k in keys}
    print(V, {k:(v[0] if len(v)==1 else 'VARIES '+'/'.join(v)) for k,v in var.items()},flush=True)
