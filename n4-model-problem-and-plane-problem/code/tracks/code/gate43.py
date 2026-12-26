"""Gates at size 4 x 3. (a) the exact full track outside (+): obeys all rules when the sign constants are dropped.
(b) real 11-of-12 (+) examples: with the missing member left out no rule may be broken."""
import json,sys,random; from om import *; from lp import load,T,track; from gate import signs,jig
from fractions import Fraction as F
c=json.load(open('../../h11-ruleout/code/cert_diag_4_3.json')); k=[z for z in c if z.startswith('hub')][0]
P=[[F(a) for a in r] for r in c['p']];Q=[[F(a) for a in r] for r in c['q']];X=[[F(a) for a in r] for r in c[k]]
print('family',c['family'],'hubs s,t',[(float(x[0]),float(x[1])) for x in X])
fam=[tuple(m) for m in c['family']]
o=OM(4,3,plus=False); print('no signs: variables',o.nv,flush=True)
# rename pieces so that members are (k,k+x,x): brute force over orders
import itertools
def names():
    S=set(fam)
    for a in itertools.permutations(range(4)):
        for b in itertools.permutations(range(3)):
            q={};ok=True
            for i in range(4):
                for x in range(3):
                    js=[m[1] for m in fam if m[0]==a[i] and m[2]==b[x]]
                    if len(js)!=1 or q.setdefault(i+x,js[0])!=js[0]: ok=False;break
                if not ok:break
            if ok and len(set(q.values()))==6: return a,[q[z] for z in range(6)],b
n=names(); print('names',n)
P=[P[i] for i in n[0]];Q=[Q[i] for i in n[1]];X=[X[i] for i in n[2]]
rn=random.Random(3)
for e in (F(1,10**6),F(1,10**9),F(1,10**12)):
    P2,Q2=jig(P,rn,e),jig(Q,rn,e); X2=[[x[0],x[1]*(1+F(rn.randint(1,10**6),10**6)*e)] for x in X]
    ok=T([p[:2] for p in P2],[q[:2] for q in Q2],[x[1]/x[0] for x in X2],track(4,3,[0,1,2])).ok(track(4,3,[0,1,2]))
    if ok: break
R=[[p[0],p[1],-1,0] for p in P2]+[[q[0],q[1],0,-1] for q in Q2]+[[0,0,-x[0],-x[1]] for x in X2]
M,bad,r=signs(o,R); v=o.violated(M,9); print('(a) moved',float(e),'all 12 together exact:',ok,'| zeros wrong',bad,'sign rules ok',r,'violated',len(v),flush=True)
print('   search without signs:'); run(o,40)
o=OM(4,3); full=o.mem[:]
for f in ('../../h10-build/p3/m43_%d.txt'%i for i in (1,2,5,12)):
    P,Q,X=load(f); ms=track(4,3,[0,1,2]); P=jig(P,rn,F(1,10**9));Q=jig(Q,rn,F(1,10**9)); A=T([p[:2] for p in P],[q[:2] for q in Q],[x[0] for x in X],ms)
    for z,m in enumerate(ms):
        if A.ok(ms[:z]+ms[z+1:]):
            M,bad,r=signs(o,[[p[0],p[1],-1,0] for p in P]+[[q[0],q[1],0,-1] for q in Q]+[[0,0,-1,-x[0]] for x in X])
            o.mem=full; a=len(o.violated(M,9)); o.mem=[g for i,g in enumerate(full) if i!=z]; b=len(o.violated(M,9)); print('(b)',f,'missing',m,'wrong constants',bad,'rules ok',r,'violated with all 12:',a,'without the missing one:',b,flush=True)
