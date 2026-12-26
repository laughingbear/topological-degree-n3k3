# second, separate program for the Z_2^2 lemma: plain encoding, all 495 signs as own variables, equalities as clauses, cadical + own list of windows; proof file
import itertools as I
from pysat.solvers import Solver
P=['a00','a01','a10','a11','b00','b01','b10','b11','c00','c01','c10','c11'];V={}
for q in I.combinations(range(12),4):V[q]=len(V)+1
def s(*names):
    t=[P.index(x) for x in names];sg=1
    for i in range(4):
        for j in range(i+1,4):
            if t[i]>t[j]:sg=-sg
    return sg*V[tuple(sorted(t))]
X=lambda x,y:'%d%d'%((int(x[0])+int(y[0]))%2,(int(x[1])+int(y[1]))%2)
B=['00','01','10','11'];mem=[('a'+X(u,v),'b'+u,'c'+v) for u in B for v in B]
def win(st,u,v):return ['a'+X(u,v),'a'+X(X(u,v),st),'b'+u,'b'+X(u,st),'c'+v,'c'+X(v,st)]
def build(steps,free=True):
    C=[]
    for a,b in I.combinations(P,2):
        for p,q,r,t in I.combinations([x for x in P if x not in(a,b)],4):
            tr=[(s(a,b,p,q),s(a,b,r,t)),(-s(a,b,p,r),s(a,b,q,t)),(s(a,b,p,t),s(a,b,q,r))]
            for e in I.product((0,1),repeat=6):    # forbid all three products + or all three -
                pr=[(1-2*e[2*i])*(1-2*e[2*i+1]) for i in range(3)]
                if len(set(pr))==1:C.append([-(1-2*e[2*i+j])*tr[i][j] for i in range(3) for j in(0,1)])
    if free:
        for T,U in I.combinations(mem,2):
            com=set(T)&set(U)
            for drop in ([next(iter(com))] if com else T+U):
                # vectors: remaining, linear relation; crossing iff T side one sign and U side the other
                vec=[x for x in T if x!=drop]+[x for x in U if x!=drop]
                if com:vec=[drop]+vec
                co=[(-1)**i*s(*[y for j,y in enumerate(vec) if j!=i]) for i in range(5)]
                w=[(c if x in T else -c) for x,c in zip(vec,co) if not(com and x==drop)]
                C.append(list(w));C.append([-z for z in w])
    base=None
    for st in steps:
        for u,v in I.product([x for x in B if x[st.index('1')]=='0'],repeat=2):
            w=win(st,u,v)
            if base is None:base=w;continue
            for f in I.combinations(range(6),4):
                p,q=s(*[base[i] for i in f]),s(*[w[i] for i in f]);C+=[[p,-q],[-p,q]]
    return C
for nm,st,fr in(('both steps',['10','01'],1),('one step',['10'],1),('no equal windows',[],1),('both steps, crossings allowed',['10','01'],0)):
    C=build(st,fr);S=Solver(name='cadical153',bootstrap_with=C);print(nm,'variables',len(V),'clauses',len(C),'SAT' if S.solve() else 'UNSAT',flush=True)
C=build(['10','01']);S=Solver(name='glucose4',bootstrap_with=C,with_proof=True);S.solve();pr=S.get_proof();open('z2.drup','w').write('\n'.join(pr)+'\n');open('z2.cnf','w').write('p cnf %d %d\n'%(len(V),len(C))+''.join(' '.join(map(str,c))+' 0\n' for c in C));print('proof lines',len(pr))
