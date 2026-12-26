# final formula again, other solvers, fresh: (S) + the stored member clauses; then heights: n=2 only
from tr import *
from pysat.solvers import Solver
T=Track(4,3);S=list(T.Sclauses());add=json.load(open('add43.json'))
for nm in ('glucose4','minisat22','cadical153'):
    t0=time.time();s=Solver(name=nm,bootstrap_with=S);
    for c in add: s.add_clause(c)
    print(nm,len(S),len(add),s.solve(),'%.0fs'%(time.time()-t0),flush=True)
# without constants from signs but with same member clauses is run 'np'
# single-deck validity: every stored member clause re-derived by itself in exact form
def valid(c):
    """negation of clause: signs fixed for the listed dets only; look for one E and a certificate that uses only these signs"""
    fix={abs(l):(-1 if l>0 else 1) for l in c}
    U=set();
    for v in fix: U|=set(T.inv[v])
    pool=[E for E in itertools.combinations(range(13),6) if U<=set(E)]
    for E in pool:
        tr=[[E.index(r) for r in m if r in E] for m in T.mem]
        O=T.omega(E);V=[[ (s if not v else s*fix[v] if v in fix else None) for s,v in row] for row in O]
        good={}
        for s in range(6):
            for g in (1,-1):
                for m in tr:
                    x=[V[s][r] for r in range(6) if r!=s and r not in m]
                    if None not in x and all(g*z>=0 for z in x) and any(x): good[s,g]=1
        for s in range(6):
            if (s,1) in good and (s,-1) in good: return True
        for a,b,c_ in itertools.combinations(range(6),3):
            W=[V[b][c_],V[c_][a],V[a][b]]
            if None in W or not any(W): continue
            for tot in (1,-1):
                if all(x==0 or (s,x*tot) in good for s,x in zip((a,b,c_),W)): return True
    return False
print('stored clauses certified one by one:',sum(valid(c) for c in add),'of',len(add))
