# Rank-3 test: path p_1..p_n in R^3 (n = V-1), arcs e_i=(i,i+1). Cell (i,j), j>=i+2: origin in tet(p_i,p_i+1,p_j,p_j+1)
# <=> spherical arc e_i meets the antipode of arc e_j.  Max number N of such cells over uniform rank-3 chirotopes.
import itertools, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def perm_sign(t):
    s=1
    for i in range(len(t)):
        for j in range(i):
            if t[j]>t[i]: s=-s
    return s
def build(n):
    var={S:i+1 for i,S in enumerate(itertools.combinations(range(1,n+1),3))}; top=[len(var)]; cl=[]
    chi=lambda t: var[tuple(sorted(t))]*perm_sign(t)
    for S in itertools.combinations(range(1,n+1),5):
        for lam in S:
            a,b,c,d=[x for x in S if x!=lam]
            t=[chi((lam,a,b)),chi((lam,c,d)),chi((lam,a,c)),chi((lam,b,d)),chi((lam,a,d)),chi((lam,b,c))]
            for e in (1,-1):
                for x0 in (1,-1):
                    for x2 in (1,-1):
                        for x4 in (1,-1):
                            vals=[x0,e*x0,x2,-e*x2,x4,e*x4]
                            cl.append([-l if v>0 else l for l,v in zip(t,vals)])
    def new(): top[0]+=1; return top[0]
    cells={}
    for i in range(1,n-2):
        for j in range(i+2,n):
            L=[chi((i+1,j,j+1)),-chi((i,j,j+1)),chi((i,i+1,j+1)),-chi((i,i+1,j))]
            y=new()   # y <-> all equal
            cl.append([-y,-L[0],L[1]]);cl.append([-y,-L[1],L[2]]);cl.append([-y,-L[2],L[3]]);cl.append([-y,-L[3],L[0]])
            cl.append([y]+L); cl.append([y]+[-l for l in L])
            cells[(i,j)]=(y,L[0])
    return var,cl,cells,top[0]
def solve(n,K,show=False):
    var,cl,cells,top=build(n); ys=[c[0] for c in cells.values()]
    if K>len(ys): return False
    c=CardEnc.atleast(lits=ys,bound=K,top_id=top,encoding=EncType.totalizer)
    with Cadical153(bootstrap_with=cl) as S:
        S.append_formula(c.clauses)
        if not S.solve(): return False
        if show:
            m=set(S.get_model())
            for i in range(1,n-2):
                print("   "+"  "*(i-1)+" ".join((("+" if cells[(i,j)][1] in m else "-") if cells[(i,j)][0] in m else ".") for j in range(i+2,n)))
        return True
if __name__=="__main__":
    V=int(sys.argv[1]); n=V-1; t=time.time(); K=0
    while solve(n,K+1): K+=1
    print(f"V={V}: cells {(V-3)*(V-4)//2}, max N = {K}, floor((V-3)^2/4) = {(V-3)**2//4}  ({time.time()-t:.0f}s)",flush=True)
    solve(n,K,True)
