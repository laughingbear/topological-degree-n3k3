import sys
sys.path.insert(0,'/home/claude/gap1/B220/work'); import sat
from pats import *; from mysat import M,par
from itertools import combinations as comb
i=61; p=read()[i]; tok,ring,rown,W,own=info(p); Q=sat.read('/home/claude/gap1/B220/work/final137.pat')[i]
m=M(p['n'],ring,rown,True); m.start(); r=m.solve(tok+W); print('mine',r)
v=lambda l:(m.model[abs(l)-1]>0)==(l>0)
N=sat.Model(Q,True,True); L=N.L; A={}
for k,x in L.V.d.items():
    if k[0]=='c' and max(k[1])<=N.g: A[x]=v(m.o(*k[1]))
    elif k[0]=='s': A[x]=v(m.d(*k[1]))
    elif k[0]=='N': A[x]=v(m.E(k[1],k[2]))
inv={x:k for k,x in L.V.d.items()}
bad=[c for c in N.C if all(abs(x) in A and A[abs(x)]!=(x>0) for x in c)]
un={inv[abs(x)] for c in N.C for x in c if abs(x) not in A}; print('unknown',len(un),'broken clauses of sat.py',len(bad))
for c in bad[:6]: print([(('' if x>0 else '-'),inv[abs(x)]) for x in c])
# does the learned part agree: solve sat.py with chi, s fixed to my values
from pysat.solvers import Solver
R=Solver('glucose4',bootstrap_with=N.rclauses)
nm=[L.V(('c',f)) for f in comb(N.named,5)]; As=[x if A[x] else -x for x in nm]
print('second model consistent with my signs',R.solve(assumptions=As))
for T in comb(N.named,4):
    for sg in (1,-1):
        if A[L.N(T,sg)]: continue
        cl=N.rules(T,sg)
        br=[c for c in cl if all(A[abs(x)]!=(x>0) for x in c if x!=-L.N(T,sg))]
        if br and not R.solve(assumptions=As+[sg*L.chi(*T,N.nr)]): print('sat.py would learn',T,sg,len(br),'mine: r there',m.S2.solve(assumptions=[m.T(k) for k in tok+W]+[x if v(x) else -x for x in m.o5]+[sg*m.o(*T,m.R)]), [inv[abs(x)] for x in br[0]])
