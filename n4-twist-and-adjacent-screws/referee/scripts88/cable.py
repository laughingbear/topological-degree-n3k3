import sys,random,json; sys.path.insert(0,'/home/claude/review88/rev')
from core import *; from q88 import *
def cable(G,m,rng,M=1000,eps=10**4,offs=None):
    V=len(G); offs=offs or {(k,j):tuple(rng.randint(-eps,eps) for _ in range(4)) for k in range(m) for j in range(V)}
    C=[tuple(M*c+o for c,o in zip(G[j],offs[(k,j)])) for k in range(m) for j in range(V)]
    return C,offs
rng=random.Random(3)
for name,m in [('screw14',2),('F14_0.7',2),('S14_1.0',2),('sig14',2),('F14_0.5',3)]:
    G=[tuple(p) for p in json.load(open('/home/claude/review88/data/%s.json'%name))['G']]; V=len(G)
    C,offs=cable(G,m,rng)
    Cs=flip_odd(C)
    # cable of Gamma* with offsets s_j u_j (0-based j even <-> label odd <-> flipped)
    S=flip_odd(G); offs2={(k,j):(neg(o) if j%2==0 else o) for (k,j),o in offs.items()}
    C2,_=cable(S,m,rng,offs=offs2)
    same=(Cs==C2)
    A,B,_=AB(C); As,Bs,_=AB(Cs); A0,B0,_=AB(G)
    out=dict(name=name,m=m,twist_commutes=same,
             x=(xx(C),m*m*xx(G)), x2=(x2(C),m*m*x2(G)), x2_star=(x2(Cs),m*m*x2(S)), x_star=(xx(Cs),m*m*xx(S)),
             b=(sum(B)/2, m*m*sum(B0)/2), V=(m*V), Zs_cable=x2(C)-sum(B)/2-m*V/2, Zs_base=x2(G)-sum(B0)/2-V/2)
    print(json.dumps(out),flush=True)
