# author's 14 rules, typed from the table by parsing PROOFS-ramsey.md; rank-5 check with my encoder; then UNSAT with only these rules
import re,sys
from enc import *
P=((0,1,2),(0,3,4),(1,5,6)); QQ=((0,1,2),(0,3,4),(5,6,7))
# my role numbers: P: T1=(0,1,2)=(x,y,z), T2=(0,3,4)=(x,u,u*), T3=(1,5,6)=(y,v,v*); Q: (x,p,p*),(x,q,q*),(r,r*,r**)
RP={'x':0,'y':1,'z':2,'u':3,'u*':4,'v':5,'v*':6}; RQ={'x':0,'p':1,'p*':2,'q':3,'q*':4,'r':5,'r*':6,'r**':7}
rules=[]
for line in open('PROOFS-ramsey.md'):
    m=re.match(r'\| ([PQ]\d) \| (.*?) \| (.*?) \| (.*?) \|',line)
    if m:
        R=RP if m[1][0]=='P' else RQ
        pos=[tuple(R[a] for a in q.split()) for q in re.findall(r'\[(.*?)\]',m[2])]
        neg=[tuple(R[a] for a in q.split()) for q in re.findall(r'\[(.*?)\]',m[3])]
        rules.append((m[1],P if m[1][0]=='P' else QQ,[(q,1) for q in pos]+[(q,-1) for q in neg],m[4]))
print(len(rules),'rules')
ok={}
for nme,key,r,u in rules:
    R=r5(key); f=lambda s:[s*v*psign(q)*R.V[tuple(sorted(q))+(R.e,)] for q,v in r]
    a,b=R.S.solve(assumptions=f(1)),R.S.solve(assumptions=f(-1))
    print(nme,len(r),'row:', 'sat' if a else 'UNSAT','reversed:','sat' if b else 'UNSAT','every proper part sat:',all(R.S.solve(assumptions=f(1)[:i]+f(1)[i+1:]) for i in range(len(r))))
for mode,wins in (('9',list(WIN.values())),('8',list(WIN.values())[1:])):
    E=Enc(wins);S=Solver('cadical153')
    for c in E.G()|E.F(): S.add_clause(c)
    C=set()
    for nme,key,r,u in rules:
        for m in BY[key]:
            for s in (1,-1): E.add([-s*v*E.L(*[m[i] for i in q]) for q,v in r],C)
    for c in C:S.add_clause(c)
    print(mode,'windows, only the 14 printed rules: clauses C',len(C),'->','SAT' if S.solve() else 'UNSAT',flush=True)
