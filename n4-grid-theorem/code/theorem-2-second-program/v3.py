# Third program (coordinator), written from the statement only: homogeneous 4 x 4 grid, sign conditions, circle clauses learned here
import itertools as I, sys, time, random, json
from pysat.solvers import Solver
D=[(0,0),(0,1),(1,0),(1,1)]                       # rows/columns = x1*d1+x2*d2
pts=[('b',u) for u in D]+[('c',v) for v in D]+[('a',(x,y)) for x in (0,1,-1) for y in (0,1,-1)]
ix={p:i for i,p in enumerate(pts)}; n=len(pts); assert n==17
sub=lambda u,v:(u[0]-v[0],u[1]-v[1])
M=[(ix['a',sub(u,v)],ix['b',u],ix['c',v]) for u in D for v in D]
def srt(t):
    s=1; t=list(t)
    for i in range(len(t)):
        for j in range(len(t)-1-i):
            if t[j]>t[j+1]: t[j],t[j+1]=t[j+1],t[j]; s=-s
    return s,tuple(t)
# union-find with signs for equal windows
par={q:(1,q) for q in I.combinations(range(n),4)}
def root(q):
    s=1
    while par[q][1]!=q: s*=par[q][0]; q=par[q][1]
    return s,q
HOM='nohom' not in sys.argv
def glue(t,u):
    s,q=srt(t); r,p=srt(u); a,q=root(q); b,p=root(p); e=s*a*r*b
    if q==p:
        if e!=1: raise SystemExit('windows force a sign to be its own negative')
    else: par[q]=(e,p)
def win(base,step):          # base=(u0,v0), step in {(0,1),(1,0),(1,1)}; the 2x2 window in fixed point order
    (u,v)=base; add=lambda w:(w[0]+step[0],w[1]+step[1]); d=sub(u,v)
    return [ix['a',sub(d,step)],ix['a',d],ix['a',add(d)],ix['b',u],ix['b',add(u)],ix['c',v],ix['c',add(v)]]
W=[win(((0,0),(0,0)),(1,1))]
for st in ((1,0),(0,1)):
    lo=[(0,0),(0,1)] if st==(1,0) else [(0,0),(1,0)]
    W+=[win((u,v),st) for u in lo for v in lo]
assert len(W)==9
if HOM:
    for w in W[1:]:
        for f in I.combinations(range(7),4): glue([W[0][i] for i in f],[w[i] for i in f])
roots=sorted({root(q)[1] for q in par}); num={q:i+1 for i,q in enumerate(roots)}
def chi(*t): s,q=srt(t); a,q=root(q); return s*a*num[q]
def gp(X,N,r):               # three-term relations of rank r for points 0..N-1; X = literal
    for A in I.combinations(range(N),r-2):
        R=[p for p in range(N) if p not in A]
        for p,q,s,t in I.combinations(R,4):
            P=[(X(*A,p,q),X(*A,s,t)),(-X(*A,p,s),X(*A,q,t)),(X(*A,p,t),X(*A,q,s))]   # sum of products = 0
            for sg in (1,-1):
                for e in I.product((1,-1),repeat=3): yield [z*l for (a,b),k in zip(P,e) for z,l in ((-k,a),(-k*sg,b))]
def norm(c):
    c=set(c); return None if any(-l in c for l in c) else tuple(sorted(c))
base=set()
for c in gp(chi,n,4):
    c=norm(c)
    if c: base.add(c)
ngp=len(base)
# dependency signs of 5 vectors v0..v4 in R^4: coefficient i = (-1)^i det(others)
def dep(v): return [(-1)**i*chi(*(v[:i]+v[i+1:])) for i in range(5)]
def nofree(T,U):             # clauses: no crossing of two members
    com=[p for p in T if p in U]
    if len(com)==1:
        a=com[0]; t=[p for p in T if p!=a]; u=[p for p in U if p!=a]; k=dep([a]+t+u); pat=[k[1],k[2],-k[3],-k[4]]
        for s in (1,-1): yield [-s*l for l in pat]
    else:
        for o in list(T)+list(U):
            t=[p for p in T if p!=o]; u=[p for p in U if p!=o]; k=dep(t+u); pat=k[:len(t)]+[-l for l in k[len(t):]]
            for s in (1,-1): yield [-s*l for l in pat]
for T,U in I.combinations(M,2):
    assert len(set(T)&set(U))<=1
    for c in nofree(T,U):
        c=norm(c)
        if c: base.add(c)
print('variables',len(num),'relations',ngp,'with no-crossing',len(base),flush=True)
# lifts: can three triangles be faces over a given sign pattern?
class Lift:
    def __init__(s,tris,m):
        s.m=m; s.v={q:i+1 for i,q in enumerate(I.combinations(range(m+1),5))}; e=m
        X=lambda *t:(lambda r:r[0]*s.v[r[1]])(srt(t)); s.S=Solver(name='cadical153' if False else 'glucose4')
        for c in gp(X,m+1,5):
            c=norm(c)
            if c: s.S.add_clause(c)
        for T in tris:
            o=[p for p in range(m+1) if p not in T]
            for p,q,r in I.combinations(o,3):
                l=[X(*T,p,q),X(*T,q,r),X(*T,r,p)]; s.S.add_clause(l); s.S.add_clause([-x for x in l])
        s.low={f:X(*f,e) for f in I.combinations(range(m),4)}
    def test(s,sig):         # sig: dict 4-set -> bool. returns None if a lift exists, else a small core
        A={ (s.low[f] if b else -s.low[f]):f for f,b in sig.items()}
        if s.S.solve(assumptions=list(A)): return None
        core=[A[l] for l in s.S.get_core()]
        for f in list(core):
            r=[g for g in core if g!=f]
            if not s.S.solve(assumptions=[s.low[g] if sig[g] else -s.low[g] for g in r]): core=[g for g in r if g in {A[l] for l in s.S.get_core()}]
        return [(f,sig[f]) for f in core]
def shape(tr):               # canonical local labelling: list of points and local triangles
    P=[]; 
    for T in tr:
        for p in T:
            if p not in P: P.append(p)
    return P,tuple(tuple(sorted(P.index(p) for p in T)) for T in tr)
lifts={}; places={}
for tr in I.permutations(M,3):
    for o in I.product(*[list(I.permutations(T)) for T in tr]):
        P,sh=shape(o); places.setdefault(sh,{})[tuple(P)]=1
print('shapes',{k:len(v) for k,v in places.items()},flush=True)
main=Solver(name='glucose4'); allc=set(base)
for c in base: main.add_clause(c)
rules=[]; t0=time.time(); it=0
use='nocircle' not in sys.argv
while True:
    it+=1
    if not main.solve(): print('ROUND',it,'UNSAT  rules',len(rules),'clauses',len(allc),'%.0fs'%(time.time()-t0),flush=True); break
    mod=set(l for l in main.get_model()); val=lambda *t:chi(*t) in mod
    if not use: print('SAT without circle rules'); break
    found=0; tr3=list(I.combinations(M,3)); random.seed(it); random.shuffle(tr3)
    for tr in tr3:
        P,sh=shape(tr)
        if sh not in lifts: lifts[sh]=Lift(sh,len(P))
        core=lifts[sh].test({f:val(*[P[i] for i in f]) for f in I.combinations(range(len(P)),4)})
        if core is None: continue
        found+=1; rules.append((sh,core)); new=0
        for Q in places[sh]:
            l=[(1 if b else -1)*chi(*[Q[i] for i in f]) for f,b in core]
            for s in (1,-1):
                c=norm([-s*x for x in l])
                if c and c not in allc: allc.add(c); main.add_clause(c); new+=1
        if found>=3: break
    print('round',it,'circles found',found,'rules',len(rules),[len(r[1]) for r in rules[-3:]],'clauses',len(allc),'%.0fs'%(time.time()-t0),flush=True)
    if not found: print('SAT WITH ALL CIRCLE CONDITIONS'); json.dump([list(q)+[val(*q)] for q in I.combinations(range(n),4)],open('model.json','w')); break
json.dump([[list(map(list,sh)),[[list(f),b] for f,b in r]] for sh,r in rules],open('rules3.json','w'))
mx=len(num); cl=[c for c in allc]; open('final3.cnf','w').write('p cnf %d %d\n'%(mx,len(cl))+'\n'.join(' '.join(map(str,c))+' 0' for c in cl)+'\n')
