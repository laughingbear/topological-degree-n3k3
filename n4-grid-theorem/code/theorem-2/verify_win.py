# one-file check: (1) every clause of core_w8.cnf is a clause of the independent encoding (GP / free / circle rule); (2) z3: core unsat.
# the 14 circle rules themselves: python3 rules.py
import os;os.environ['WINS']='1,3,5,7,2,4,6,8'
import json,z3
from indep import *
G=gpclauses();F=freeclauses();C=circleclauses(json.load(open('library.json')))
L=[tuple(sorted(map(int,l.split()[:-1]))) for l in open('core_w8.cnf').read().split('\n')[1:] if l.strip()]
n=[0,0,0]
for c in L:
    if c in F:n[1]+=1
    elif c in G:n[0]+=1
    elif c in C:n[2]+=1
    else: raise SystemExit(('NOT IN ENCODING',c))
print('windows',len(WIN),'core clauses',len(L),'= GP',n[0],'free',n[1],'circle',n[2],'; variables',len(roots))
s=z3.SolverFor('QF_FD');s.from_file('core_w8.cnf');print('z3:',s.check())
