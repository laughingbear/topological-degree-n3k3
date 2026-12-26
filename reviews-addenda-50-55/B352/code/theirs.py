from tr import *
import gzip
src=open('second.py').read(); T=Track(4,3); exec(src[src.index('def valid'):src.index("print('stored")])
mine=None
names={}
for l in open('/home/claude/blitzC/h12-prover/out/track43_names.txt'):
    w=l.split(); 
    if len(w)==5: names[int(w[0])]=w[1:]
print('names',len(names),'expected',len(T.var))
ix={n.lower():i for i,n in enumerate(T.name)}
S0=set(frozenset(c) for c in T.Sclauses());print('my S clauses, distinct',len(S0))
cl=[]
with gzip.open('/home/claude/blitzC/h12-prover/out/track43.cnf.gz','rt') as f:
    for l in f:
        if l[0] in 'pc': continue
        cl.append([int(z) for z in l.split()[:-1]])
for flip in itertools.product((1,-1),repeat=2):
    mp={}
    for v,w in names.items():
        t=[ix[a] for a in w];inv=sum(t[i]>t[j] for i in range(4) for j in range(i+1,4))
        sg=(-1)**inv*(flip[0] if 'e3' in w else 1)*(flip[1] if 'e4' in w else 1)
        mp[v]=T.var[tuple(sorted(t))]*sg
    tr=lambda c:frozenset(mp[abs(l)]*sgn(l) for l in c)
    k=sum(tr(c) in S0 for c in cl[::50]);print('flip',flip,k,'of',len(cl[::50]))
    if k>0.9*len(cl[::50]): break
rest=[];hit=set()
for c in cl:
    c=tr(c)
    if c in S0: hit.add(c)
    else: rest.append(c)
print('S clauses matched',len(hit),'other clauses',len(rest),flush=True)
from pysat.solvers import Solver
s=Solver(name='cadical153',bootstrap_with=[list(c) for c in S0])
for c in rest: s.add_clause(list(c))
print('theirs contradictory:',not s.solve(),flush=True)
memo=0;bad=[]
t0=time.time()
for i,c in enumerate(rest):
    if not valid(c): bad.append(sorted(c))
    if time.time()-t0>420: print('stopped at',i);break
print('author member clauses certified by my rule:',i+1-len(bad),'not',len(bad),bad[:3])
