"""Reads ONLY files/. (1) small CNF unsatisfiable; it follows from the listed rules. (2) random (+) rays: whenever all premises of a listed rule hold,
the exact LP (heights and points free) refuses its members. (3) real 11-member tracks: no rule applies that uses only their members."""
import re,random,time,itertools; from fractions import Fraction as F; from pysat.solvers import Solver
from lp import T,load,track; from gate import jig
R=[]
for l in open('../files/member_rules.txt'):
    if l[0]=='#': continue
    n,E,pa,pr=l.split(' | '); R.append((int(n),{tuple(z.split()) for z in re.findall(r'\(([^)]*)\)',pa)},[(tuple(a.split()),1 if s=='>' else -1) for a,s in re.findall(r'\[([^\]]*)\] ([<>])',pr)]))
cl=[[int(z) for z in l.split()[:-1]] for l in open('../files/track43_small.cnf') if l[0] not in 'pc']
for nm in ('cadical153','glucose4','minisat22'):
    with Solver(name=nm,bootstrap_with=cl) as S: print('small CNF',len(cl),'clauses',nm,'satisfiable:',S.solve())
var={tuple(l.split()[1:]):int(l.split()[0]) for l in open('../files/variables.txt') if l[0]!='#'}
a={tuple(sorted(-s*var[S] for S,s in pr)) for _,_,pr in R}; b={tuple(sorted(c)) for c in cl}; print('member rules listed',len(R),'all in the CNF:',a<=b)
ids=[l.replace('|',' ').split() for l in open('../files/sign_rules.txt') if l[0]!='#']
D4=lambda M:sum((-1)**(i+j+1)*(M[0][i]*M[1][j]-M[0][j]*M[1][i])*(lambda k,l:M[2][k]*M[3][l]-M[2][l]*M[3][k])(*[z for z in range(4) if z not in(i,j)]) for i,j in itertools.combinations(range(4),2))
def rays(P,Q,X):
    m={'e%d'%(i+1):[int(i==j) for j in range(4)] for i in range(4)}
    for i,p in enumerate(P): m['p%d'%i]=[p[0],p[1],1,0]
    for i,q in enumerate(Q): m['q%d'%i]=[q[0],q[1],0,1]
    for i,x in enumerate(X): m['x%d'%i]=[0,0,1,x]
    return m
rn=random.Random(8); hit=set(); tests=wrong=cf=sb=0; t0=time.time()
idc=lambda ms:[tuple(int(z[1:]) for z in m) for m in ms]
while time.time()-t0<70:
    s=rn.choice([.3,1,2,4]); e=lambda:F(round(10**6*2.718281828**rn.gauss(0,s))+1,10**6)
    P=[[e(),e()] for _ in range(4)];Q=[[e(),-e()] for _ in range(6)];X=[e() for _ in range(3)]; m=rays(P,Q,X); cf+=1
    val={S:D4([m[z] for z in S]) for S in var}
    if 0 in val.values(): continue
    tr=[(v if val[S]>0 else -v) for S,v in var.items()]; ts=set(tr); sb+=sum(not any(l in ts for l in c) for c in cl[:len(cl)-len(R)])
    ap=[r for r in R if all(val[S]*g>0 for S,g in r[2])]; ap.sort(key=lambda r:r[0] in hit); A=T(P,Q,X,track(4,3,[0,1,2]))
    for r in ap[:12]: tests+=1; hit.add(r[0]); wrong+=A.ok(idc(r[1]))
print('random rays',cf,'broken sign clauses',sb,'rule tests',tests,'different rules met',len(hit),'of',len(R),'LP disagrees',wrong)
for i,dr in ((1,(0,2)),(2,(2,0)),(5,(1,2))):
    P,Q,X=load('../../h10-build/p3/m43_%d.txt'%i); P=jig(P,rn,F(1,10**9)); Q=jig(Q,rn,F(1,10**9)); m=rays(P,Q,[x[0] for x in X])
    u=[r for r in R if all((a,b) != dr for a,_,b in idc(r[1]))]; ap=[r[0] for r in u if all(D4([m[z] for z in S])*g>0 for S,g in r[2])]
    print('real 11 members m43_%d without'%i,dr,': rules on its members',len(u),'that apply (must be 0):',len(ap),'| rules with the missing one that apply:',sum(all(D4([m[z] for z in S])*g>0 for S,g in r[2]) for r in R)-len(ap))
