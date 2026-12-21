import json, collections, math
from crit import v2
rows=json.load(open('family.json'))
ev=lambda v: eval(v) if isinstance(v,str) else v
for R in rows:
    for k in list(R): R[k]=ev(R[k])
def vcoinc(V,a,b,steps=range(1)):
    return any(((a*m+V//2)%V==0 and (b*m+V//2)%V==0) for m in range(V))
print('same-v2 screws with exact x defined:')
for R in rows:
    if R['samev2'] and R['x'] is not None: print('  ',R['V'],R['r'],R['s'],'x=',R['x'],'pert',R['px'],'rs=',R['r']*R['s'],'vertex coincidence',vcoinc(R['V'],R['r'],R['s']))
print('same-v2 & exact undefined: vertex coincidence?',collections.Counter(vcoinc(R['V'],R['r'],R['s']) for R in rows if R['samev2'] and R['x'] is None))
print('diff-v2 screws with x2 exact undefined:')
for R in rows:
    if not R['samev2'] and R['x2'] is None:
        V=R['V']; h=V//2; rr=[(t%h if 2*(t%h)<=h else t%h-h) for t in (R['r'],R['s'])]
        print('  ',V,R['r'],R['s'],'pert',R['px2'],'half reps',rr,'v2 half reps',[v2(t) for t in rr])
# twisted side
T=collections.Counter()
for R in rows:
    a,b=R['ab*']; tgt=a*b
    T[('samev2*' if v2(a)==v2(b) else 'diffv2*', 'defined' if R['x*'] is not None else 'UNDEF', 'eq' if R['x*']==tgt else 'NEQ','pass' if R['cx*'][1] else 'fail')]+=1
print('twisted x* vs (V/2-r)(V/2-s):'); [print('  ',k,v) for k,v in sorted(T.items())]
T=collections.Counter()
for R in rows:
    a,b=R['ab*']; tgt=2*a*b
    T[('s*<V/4' if 4*max(abs(a),abs(b))<R['V'] else 'wide','samev2*' if v2(a)==v2(b) else 'diffv2*', 'defined' if R['x2*'] is not None else 'UNDEF', 'eq' if R['x2*']==tgt else 'NEQ','pass' if R['cx2*'][1] else 'fail')]+=1
print('twisted x2* vs 2(V/2-r)(V/2-s):'); [print('  ',k,v) for k,v in sorted(T.items())]
# sigma
T=collections.Counter()
for R in rows:
    V=R['V']
    T[('s<V/4' if 4*R['s']<V else 'wide','samev2' if R['samev2'] else 'diff','def' if R['sig'] is not None else 'UNDEF','eq' if R['sig']==2*R['r']*R['s'] else 'NEQ','pass' if R['csig'][1] else 'fail')]+=1
print('sigma vs 2rs:'); [print('  ',k,v) for k,v in sorted(T.items())]
# diff-v2, crit fail but x=rs: min V/2 - s
print('x criterion: diff-v2 pass/fail by (V/2-s):')
D=collections.defaultdict(collections.Counter)
for R in rows:
    if R['samev2']: continue
    D[R['V']//2-R['s']][('pass' if R['cx'][1] else 'fail', 'eq' if R['x']==R['r']*R['s'] else 'NEQ')]+=1
for k in sorted(D): print('  V/2-s =',k,dict(D[k]))
