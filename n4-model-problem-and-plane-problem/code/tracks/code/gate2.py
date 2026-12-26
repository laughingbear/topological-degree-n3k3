"""Gate for the SECOND program: real rays must satisfy every one of its clauses (4 x 3 without the missing member)."""
import sys,random; from fractions import Fraction as F
fn,dr=sys.argv[1],sys.argv[2]; sys.argv=['check2.py','../out/cert43.json','4','3','none',dr]
exec(open('check2.py').read().split("if __name__=='__main__':")[0])
from lp import load,T,track; from gate import jig
P,Q,X=load(fn); r2=random.Random(4); P=jig(P,r2,F(1,10**9)); Q=jig(Q,r2,F(1,10**9)); ms=[m for m in track(4,3,[0,1,2]) if '%d%d'%(m[0],m[2])!=dr]
print('11 members together, exact:',T([p[:2] for p in P],[q[:2] for q in Q],[x[0] for x in X],ms).ok(ms))
m={'e%d'%(i+1):[int(i==j) for j in range(4)] for i in range(4)}
for i,p in enumerate(P): m['p%d'%i]=[p[0],p[1],1,0]
for i,q in enumerate(Q): m['q%d'%i]=[q[0],q[1],0,1]
for i,x in enumerate(X): m['x%d'%i]=[0,0,1,x[0]]
val={}
for S,v in VAR.items(): d=det([m[n] for n in S]); assert d!=0; val[v]=d>0
br=[i for i,c in enumerate(CNF) if not any(val[abs(l)]==(l>0) for l in c)]
print(fn,'without',dr,': broken clauses',len(br),'of',len(CNF),flush=True)
