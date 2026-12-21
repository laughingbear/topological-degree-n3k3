import json, collections
rows=json.load(open('family.json'))
def ev(v): return v if not isinstance(v,str) else eval(v)
for r in rows:
    for k in list(r): r[k]=ev(r[k]) if isinstance(r[k],str) else r[k]
viol=[]; C=collections.Counter()
for R in rows:
    V,r,s=R['V'],R['r'],R['s']
    for name in ('','*'):
        a,b=R['ab'+name]
        for q,f,pred in (('x',1,None),('x2',2,None)):
            app,ok=R['c'+q+name]
            if app and ok:
                C['pass_'+q+name]+=1
                if R[q+name]!=f*a*b or R['p'+q+name]!=[f*a*b]: viol.append((V,r,s,q+name,R[q+name],R['p'+q+name],f*a*b))
    app,ok=R['csig']
    if app and ok:
        C['pass_sig']+=1
        if R['sig']!=2*r*s or R['psig']!=[2*r*s]: viol.append((V,r,s,'sig',R['sig'],R['psig']))
print('criterion passes:',dict(C)); print('violations of Theorem S:',viol)
# x = rs pattern
def tab(cond,label,q='x',f=1):
    T=collections.Counter(); ex=[]
    for R in rows:
        if not cond(R): continue
        V,r,s=R['V'],R['r'],R['s']; tgt=f*r*s
        exact=R[q]; pert=R['p'+q]
        stable=(len(pert)==1 and None not in pert)
        key=('exact-defined' if exact is not None else 'exact-UNDEF', 'pert-stable' if stable else 'pert-UNSTABLE',
             'eq' if (exact==tgt if exact is not None else (stable and pert[0]==tgt)) else 'NEQ',
             'samev2' if R['samev2'] else 'diffv2', 'crit-pass' if R['c'+q][1] else 'crit-fail')
        T[key]+=1
        if len(ex)<400: ex.append((V,r,s,exact,pert,tgt,R['samev2']))
    print('\n==',label,'target',f,'rs  n=',sum(T.values()))
    for k,v in sorted(T.items()): print('  ',k,v)
    return ex
exA=tab(lambda R:True,'all screws, x')
tab(lambda R:R['s']==R['r']+1,'adjacent screws, x')
ex2=tab(lambda R:4*R['s']<R['V'],'s<V/4, x2','x2',2)
tab(lambda R:True,'all screws, x2','x2',2)
print('\n x=rs failures with diff v2 (V,r,s,exact,pert,rs):')
for e in exA:
    if not e[6] and (e[3]!=e[5]): print('  ',e[:6])
print('\n x2 (s<V/4) failures:')
for e in ex2:
    if e[3]!=e[5]: print('  ',e)
