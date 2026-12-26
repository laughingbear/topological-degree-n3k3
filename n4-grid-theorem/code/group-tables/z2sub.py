from z2b import *
import random
cl0=build(['10','01'],free=False);N=len(V);sel={T:N+1+i for i,T in enumerate(mem)}
S=Solver(name='glucose4',bootstrap_with=cl0)
for T,U in I.combinations(mem,2):
    com=set(T)&set(U)
    for drop in ([next(iter(com))] if com else T+U):
        vec=[x for x in T if x!=drop]+[x for x in U if x!=drop]
        if com:vec=[drop]+vec
        co=[(-1)**i*s(*[y for j,y in enumerate(vec) if j!=i]) for i in range(5)]
        w=[(c if x in T else -c) for x,c in zip(vec,co) if not(com and x==drop)]
        S.add_clause(w+[-sel[T],-sel[U]]);S.add_clause([-z for z in w]+[-sel[T],-sel[U]])
inv={v:k for k,v in sel.items()};res={}
for r in range(40):
    random.seed(r);cur=list(sel.values());random.shuffle(cur)
    for x in list(cur):
        if x in cur:
            t=[y for y in cur if y!=x]
            if not S.solve(assumptions=t):k=set(S.get_core());cur=[y for y in t if y in k]
    M=[inv[x] for x in cur];v=len({p for t in M for p in t});res.setdefault((len(M),v),set()).add(tuple(sorted(M)))
print({k:len(x) for k,x in res.items()});print(min(res.items())[0],next(iter(min(res.items())[1])))
