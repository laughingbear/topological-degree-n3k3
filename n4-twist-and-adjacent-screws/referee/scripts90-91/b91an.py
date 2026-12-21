import json, collections
from crit import v2
rows=json.load(open('b91scan.json'))
C=collections.Counter(); exc=[]; neg_bad=0
def pred(R):
    V,r,s=R['V'],R['r'],R['s']
    if not R['samev2']: return ('proved-diffv2', r*s)
    if V%2==1: return ('proved-odd-samev2', r*s+V*s)
    if v2(V)<=v2(r): return ('proved-samev2-v2V<=k', r*s)
    return ('OPEN-samev2-v2V>k', r*s)
for R in rows:
    V,r,s,x=R['V'],R['r'],R['s'],R['x']
    cls='coincident' if R['coinc'] else ('not-disjoint(DEG)' if x is None else 'disjoint')
    C[(V%2,cls)]+=1
    if x is None: continue
    if R['xneg']!=-x: neg_bad+=1
    k,p=pred(R)
    okrs=(x-r*s)%(2*V)==0; okp=(x-p)%(2*V)==0
    C[(k,'x=rs mod2V' if okrs else 'x!=rs mod2V','pred OK' if okp else 'PRED FAIL')]+=1
    if not okp or not okrs: exc.append((V,r,s,x,r*s,(x-r*s)%(2*V),k))
for k,v in sorted(C.items(),key=str): print(k,v)
print('x(P(V;r,-s)) != -x:',neg_bad)
print('exceptions to x = rs mod 2V (V,r,s,x,rs,(x-rs) mod 2V,class):')
for e in exc: print('  ',e)
# x2 and sigma
D=collections.Counter(); ex2=[]
for R in rows:
    V,r,s=R['V'],R['r'],R['s']
    if V%2 or R.get('x2') is None: continue
    x2=R['x2']; d=x2-2*r*s
    key=('r<V/4' if 4*r<V else 'r>=V/4','diffv2' if not R['samev2'] else 'samev2','mod V ok' if d%V==0 else 'mod V FAIL','mod 2V ok' if d%(2*V)==0 else 'mod 2V fail')
    D[key]+=1
    if 4*r<V and not R['samev2'] and d%V: ex2.append((V,r,s,x2))
print('\nx2 vs 2rs:'); [print('  ',k,v) for k,v in sorted(D.items())]
print('x2 exceptions in proved range:',ex2[:20])
E=collections.Counter()
for R in rows:
    V,r,s=R['V'],R['r'],R['s']
    if V%2 or R.get('sig') is None: continue
    h=V//2; rr=[t%h - (h if 2*(t%h)>h else 0) for t in (r,s)]
    d=R['sig']-2*rr[0]*rr[1]
    E[('mod 2V ok' if d%(2*V)==0 else ('mod V ok' if d%V==0 else 'FAIL'))]+=1
print('\nsigma vs 2*r~s~ (reps mod V/2):',dict(E))
# authors' 18
L=[(14,2,6),(26,4,12),(30,8,14)]
print('\nsigned x, rs+|x| in {2V,4V} candidates (stable, x<0 ?):')
for R in rows:
    V,r,s,x=R['V'],R['r'],R['s'],R['x']
    if x is not None and V%2==0 and V<=30 and V>=12 and abs(x)!=r*s and (r*s+abs(x))%(2*V)==0 and (r*s-abs(x))%(2*V)!=0:
        print('  ',(V,r,s),'x=',x,'rs=',r*s,'samev2',R['samev2'])
