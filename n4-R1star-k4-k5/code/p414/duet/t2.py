import sys; import os as _os; sys.path.insert(0,_os.path.dirname(_os.path.abspath(__file__)))   # P414: was sys.path.insert(0,'/tmp/work')
from om import *
rng=np.random.default_rng(2)
def check(C,T):
    T=tuple(sorted(T)); circ=list(itertools.combinations(T,4)); ix={Q:i for i,Q in enumerate(circ)}
    cons=[]
    for F in itertools.combinations(T,5):
        subs,pats=allowed5_exact(C,F); cons.append(([ix[Q] for Q in subs],pats))
    # backtracking enumeration
    sols=[]
    order=list(range(15))
    def ok_partial(p):
        for idx,pats in cons:
            if all(i<len(p) for i in idx):
                if tuple(p[i] for i in idx) not in pats: return False
        return True
    def rec(p):
        if len(p)==15: sols.append(tuple(p)); return
        for s in (1,-1):
            p.append(s)
            if ok_partial(p): rec(p)
            p.pop()
    rec([])
    cyc=C.face(T)
    viol=0
    if cyc:
        for sv in sols:
            eta=[sv[ix[Q]]*C.pos(Q) for Q in cyc]
            ch=sum(1 for a in range(len(eta)) if eta[a]!=eta[(a+1)%len(eta)])
            if ch>2: viol+=1
    # realizable count by sampling
    real=set()
    for _ in range(20000):
        h={l:rng.normal() for l in T}; real.add(tuple(C.sigma(Q,h) for Q in circ))
    return len(sols),len(real),len(cyc) if cyc else 0,viol, real<=set(sols)
tot=0; totviol=0; cyclen={}
for trial in range(60):
    C=randconf(6,rng)
    n,r,L,v,sub=check(C,range(6)); tot+=1; totviol+=v; cyclen[L]=cyclen.get(L,0)+1
    if trial<8 or v: print(f"conf {trial}: OM liftings {n}, realisable seen {r}, cycle length {L}, edge-rule violations {v}, realisable subset of OM {sub}")
Z=zigzag(8)
for T in [(0,1,2,3,4,5),(1,2,4,5,6,7),(0,1,3,4,6,7)]:
    print("zigzag 6-set",T,check(Z,T))
print("total configs",tot,"total edge-rule violations among OM liftings",totviol,"cycle lengths",cyclen)
