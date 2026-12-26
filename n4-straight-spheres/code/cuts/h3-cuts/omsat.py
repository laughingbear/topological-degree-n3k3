# necessary sign conditions: rank r (4 or 5) sign map on corners of a sphere K. rank 4: every tetrahedron has the sign of the orientation of K.
# rank 5: for every tetrahedron f the sign of (f,p) is the orientation sign for all p.
import itertools,sys,time,random
from lib import *
from pysat.solvers import Solver
def perm_sign(t):
    s=1;t=list(t)
    for i in range(len(t)):
        for j in range(i+1,len(t)):
            if t[i]>t[j]: s=-s
    return s
def orient(F):
    F=[tuple(sorted(f)) for f in F]; tri=defaultdict(list)
    for f in F:
        for i in range(4): tri[f[:i]+f[i+1:]].append((f,(-1)**i))
    o={F[0]:1}; q=[F[0]]
    while q:
        f=q.pop()
        for i in range(4):
            for g,s in tri[f[:i]+f[i+1:]]:
                if g!=f:
                    want=-o[f]*(-1)**i*s
                    if g in o: assert o[g]==want
                    else: o[g]=want; q.append(g)
    assert len(o)==len(F); return o
def solve(n,F,r,name='cadical153',tl=None,proof=False):
    var={c:i+1 for i,c in enumerate(itertools.combinations(range(n),r))}
    o=orient(F); fixed={}
    if r==4:
        for f,s in o.items(): fixed[var[f]]=s
    else:
        for f,s in o.items():
            for p in range(n):
                if p in f: continue
                t=f+(p,); sg=perm_sign(t)*s; v=var[tuple(sorted(t))]
                if fixed.get(v,sg)!=sg: return 'conflict in fixed signs',v
                fixed[v]=sg
    S=Solver(name=name); S.append_formula([[v*s] for v,s in fixed.items()])
    nc=0
    for X in itertools.combinations(range(n),r-2):
        rest=[x for x in range(n) if x not in X]
        ps={}
        for a,b in itertools.combinations(rest,2):
            t=X+(a,b); ps[a,b]=(var[tuple(sorted(t))],perm_sign(t))
        for a,b,c,d in itertools.combinations(rest,4):
            L=[ps[a,b],ps[c,d],ps[a,c],ps[b,d],ps[a,d],ps[b,c]]
            fx=[fixed.get(v) for v,_ in L]
            # terms p=L0L1, q=-L2L3, r=L4L5 not all equal
            for tgt in (1,-1):
                for x,y,z in itertools.product((1,-1),repeat=3):
                    vals=(x,x*tgt,y,-y*tgt,z,z*tgt) # signs of chi(ordered)
                    cl=[];sat=False
                    for (v,sg),val,f in zip(L,vals,fx):
                        real=val*sg
                        if f is not None:
                            if f!=real: sat=True;break
                        else: cl.append(-v*real)
                    if sat: continue
                    if not cl: return 'direct contradiction',(X,a,b,c,d)
                    S.add_clause(cl); nc+=1
    t=time.time(); res=S.solve()
    return res,dict(vars=len(var),fixed=len(fixed),clauses=nc,sec=round(time.time()-t,1)),(S.get_model() if res else None)
def ints(K,sub=None):
    V=K['V']; ix={v:i for i,v in enumerate(V)}
    return len(V),[tuple(ix[v] for v in f) for f in K['F']]
if __name__=='__main__':
    m,r,fl=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
    K=build(m,None if fl=='none' else fl); n,F=ints(K)
    out=solve(n,F,r); print(m,r,fl,out[:2],flush=True)
