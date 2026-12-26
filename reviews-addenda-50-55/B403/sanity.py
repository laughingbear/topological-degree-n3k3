# relaxations: rho raised, object dropped, (V) dropped; SAT models re-evaluated directly
import random,copy
from itertools import combinations as C, permutations
from price import *
rng=random.Random(3);L=load();by={P['id']:P for P in L}
def direct(s):
    """evaluate model from scratch, with dictionaries, no clause objects"""
    val=s.val;n=s.n;N=n+2
    g={};c={}
    for S in C(range(N),5): g[S]=1 if val(s.V.d[('g',S)]) else -1
    for S in C(range(N),4):
        c[S]=1 if ('c',S) in s.V.d and val(s.V.d[('c',S)]) else -1
    G=lambda *t:g[tuple(sorted(t))]*psign(t); X=lambda *t:c[tuple(sorted(t))]*psign(t)
    lam=lambda S,i:(-1)**i*G(*S)*X(*(S[:i]+S[i+1:]))
    for S in C(range(N),6):
        if sum((-1)**i*G(*(S[:i]+S[i+1:]))>0 for i in range(6))!=3: return 'G2'
    for A in C(range(N),3):
        for d,e,f,h in C([x for x in range(N) if x not in A],4):
            if len({G(*A,d,e)*G(*A,f,h),-G(*A,d,f)*G(*A,e,h),G(*A,d,h)*G(*A,e,f)})==1: return 'G1'
    if s.useV:
        for A in C(range(N),2):
            for d,e,f,h in C([x for x in range(N) if x not in A],4):
                if len({X(*A,d,e)*X(*A,f,h),-X(*A,d,f)*X(*A,e,h),X(*A,d,h)*X(*A,e,f)})==1: return 'V'
    P=s.P
    for a,b,cc,d in P['T']:
        T=tuple(x+2 for x in(a,b,cc,d))
        for x in range(N):
            if x not in T and (G(*T,x)==G(*T,0))!=(x<2): return 'W'
        for x in(0,1):
            if sum(lam((x,)+T,i)>0 for i in range(5))%2==0 and s.rho<=3: return 'F2'
    for f,t,k,su in P['tri']:
        o,h=(0,1) if f=='p' else(1,0);t=tuple(x+2 for x in t);S=(o,h)+t;l=[lam(S,i) for i in range(5)]
        pat='5' if min(l)>0 else ('X' if l.count(1)==1 and l[1]>0 else '1:%d'%(t[l.index(1)-2]-2) if l.count(1)==1 and l[0]<0 else None)
        if pat is None or (k!='*' and pat!=k) or (su and pat not in('5','X')): return 'kind'
    return 'ok'
res={}
def tryit(tag,P,**kw):
    s=Pat(P,**kw);r,it=s.run()
    if r=='SAT':
        d=direct(s); r='SAT/'+d
    res.setdefault(tag,{}).setdefault(r,[]).append(P['id'])
for P in L:
    if P['n']>8: continue
    if P['rho']<3: tryit('rho+1',P,rho=P['rho']+1)
    tryit('noV',P,useV=False)
    for i in range(len(P['tri'])):
        Q=copy.deepcopy(P);f,t,k,su=Q['tri'][i]
        # drop the condition on this triangle, keep that it is clean fan triangle
        Q['tri'][i]=(f,t,'*',False)
        if (k,su)==('*',False): del Q['tri'][i]; tag='drop listed'
        elif k=='5' and su:
            Q['ring']=set(P['ring'])-{frozenset(t[:2]),frozenset(t[1:])}; tag='mark->clean'
        else: tag='weaken'
        tryit(tag,Q)
    for r in P['ring']:
        if not any(k=='5' and su and r<=set(t) for f,t,k,su in P['tri']):
            Q=copy.deepcopy(P);Q['ring'].discard(r);tryit('drop S',Q)
    Q=copy.deepcopy(P);Q['tri']=[];Q['ring']=set();tryit('bare',Q)
for t,d in res.items(): print(t,{r:len(v) for r,v in d.items()}); 
for t in('rho+1','bare','noV'): print(t,'UNSAT ids',res[t].get('UNSAT'))
