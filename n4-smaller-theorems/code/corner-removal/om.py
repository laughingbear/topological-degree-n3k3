# sign model of point sets in 4-space in which every 6 corners split 3 against 3 (all edges present, also in every part).
# Question: can one corner x have m "degree-5 edges with a normal end" in the same mutual position?
# One item: u normal (edge xu has ring p v q v2 of exactly 4 tetrahedra; pq is the diagonal inside the hole at x),
# edge uv has degree 5 with ring x q w1 w2 p.  Type A: v2 = w1.  Type B: v2 is not on the ring of uv.
# Roles in CORE are shared by all m items.  UNSAT = impossible.
import sys, time
from itertools import combinations
from pysat.solvers import Solver
def model(n):
    idx={c:i+1 for i,c in enumerate(combinations(range(n),5))}
    def lit(t):
        t=list(t);s=1
        for i in range(5):
            for j in range(i+1,5):
                if t[i]>t[j]: s=-s
        return s*idx[tuple(sorted(t))]
    C=[]
    for S in combinations(range(n),6):
        L=[(-1)**i*idx[S[:i]+S[i+1:]] for i in range(6)]
        for q in combinations(L,4): C.append(list(q)); C.append([-z for z in q])
    for S in combinations(range(n),7):
        for A in combinations(S,3):
            a,b,c,d=[z for z in S if z not in A]
            P=[(lit(A+(a,b)),lit(A+(c,d))),(-lit(A+(a,c)),lit(A+(b,d))),(lit(A+(a,d)),lit(A+(b,c)))]
            for sg in (1,-1):       # not all three products of sign sg
                for m in range(8):
                    cl=[]
                    for k,(y,z) in enumerate(P):
                        s=1 if m>>k&1 else -1      # y has sign s, z has sign s*sg
                        cl+=[-s*y,-s*sg*z]
                    C.append(cl)
    return C,lit
def same(C,lit,t,ys,flip=()):
    """all y in ys on one side of the hyperplane of t, those in flip on the other"""
    ys=list(ys);r=ys[0];f=lambda y:(-1 if y in flip else 1)*lit(tuple(t)+(y,))
    for y in ys[1:]: C.append([-f(r),f(y)]);C.append([f(r),-f(y)])
def item(C,lit,n,x,N,typ):
    u,v,p,q,v2=N['u'],N['v'],N['p'],N['q'],N['v2']
    w1=v2 if typ=='A' else N['w1']; w2=N['w2']
    for t in [(x,u,p,v),(x,u,v,q),(x,u,q,v2),(x,u,v2,p)]+[(u,v,a,b) for a,b in [(q,w1),(w1,w2),(w2,p)]]:
        same(C,lit,t,[y for y in range(n) if y not in t])
    for t in [(p,q,u,v),(p,q,u,v2)]: same(C,lit,t,[y for y in range(n) if y not in t],(x,))
ROLES={'A':['u','v','p','q','v2','w2'],'B':['u','v','p','q','v2','w1','w2']}
def build(typ,core,m,extra=0):
    n=1; names=[{} for _ in range(m)]
    for r in ROLES[typ]:
        if r in core:
            for N in names: N[r]=n
            n+=1
    for N in names:
        for r in ROLES[typ]:
            if r not in core: N[r]=n;n+=1
    n+=extra; C,lit=model(n); C.append([lit((0,1,2,3,4))])
    for N in names: item(C,lit,n,0,N,typ)
    return n,C
if __name__=='__main__':
    typ=sys.argv[1]; m=int(sys.argv[2]); cores=[tuple(sys.argv[3].split(','))] if len(sys.argv)>3 and sys.argv[3]!='all' else [c for k in range(len(ROLES[typ])-1,-1,-1) for c in combinations(ROLES[typ][1:],k)]
    for core in cores:
        if core==('',): core=()
        t0=time.time(); n,C=build(typ,core,m); s=Solver(name='cadical153',bootstrap_with=C); r=s.solve(); s.delete()
        print(typ,'m',m,'core',core,'corners',n,'POSSIBLE' if r else 'impossible',round(time.time()-t0,1),'s',flush=True)
