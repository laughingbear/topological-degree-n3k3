# table of one tetrahedron with prices: for each type the sign choices possible with total damage 0, <=1, <=2 (level-1 pairs price s1; level 2 price 3 and negative surface price 10 are not reached)
import sys,itertools,nodetab,gp,resc,sat
from nodetab import cases,key,FC,EC,negs
from pysat.card import CardEnc,EncType
S1=int(sys.argv[3]) if len(sys.argv)>3 else 1
def build(c):
    e,ac,bd,fs=c; ob=[]
    for f in range(4):
        if not fs[f]: continue
        t=FC[f];s='q' if f<2 else 'p';n=negs(e,ac,bd,f)
        kd='5' if not n else 'X' if len(n)==3 else '1:%d'%(set(EC[n[0]])&set(EC[n[1]])).pop()
        ob.append(('T',s,t,kd))
        if fs[f]==2: ob.append(('H',s,t))
    for i in range(4):
        if e[i]==0: ob.append(('S',EC[i]))
    P=sat.Pattern(0,4,[(0,1,2,3)],ob)
    M=resc.RM(P,{(0,'TO'):1,(1,'TO'):1,(2,'vB'):1},resc.HARD)
    val=[-1 if x!=1 else 1 for x in e]+[1 if ac else -1,-1 if bd else 1]
    for i,(x,y) in enumerate(EC): M.C.append([val[i]*M.L.s(0,1,x+2,y+2)])
    M.fn='/dev/null'; M.kn=[]
    return M
def lists(c):
    M=build(c); L=M.L; fs=c[3]; lits=[]
    for f in range(4):
        if fs[f]==0:
            t=tuple(sorted(x+2 for x in FC[f])); lits+= [L.s(0,*t),-L.s(1,*t)]
    from pysat.solvers import Solver
    R=Solver(name='glucose4',bootstrap_with=M.rclauses); idx=M.byN(); n5=[L.V(('c',f)) for f in itertools.combinations(M.named,5)]
    # keep only the clauses with y or N in idx
    out=[]; learned=[]; done=set()
    for t in (0,1,2):
        S=Solver(name='cadical153',bootstrap_with=M.C+learned)
        lo=[y for y,b in M.br.items() if b[:2]==(1,'TO')]
        for y,b in M.br.items():
            if b[:2]!=(1,'TO'): S.add_clause([-y])
        k=t//S1
        if lo:
            enc=CardEnc.atmost(lits=lo,bound=k,top_id=L.V.n+5,encoding=EncType.seqcounter)
            for cl in enc.clauses: S.add_clause(cl)
        for v in done: S.add_clause([-l if x else l for l,x in zip(lits,v)])
        got=[]
        while S.solve():
            m=S.get_model(); val=lambda l:(m[abs(l)-1]>0)==(l>0) if abs(l)<=len(m) else l<0
            A=[x if val(x) else -x for x in n5]; new=False
            for (T,sg),cl in idx.items():
                N=L.N(T,sg)
                if val(N) or all(any(val(l) for l in c_ if l!=-N) for c_ in cl): continue
                tgt=sg*L.chi(*T,M.nr)
                if R.solve(assumptions=A+[tgt]): continue
                core=[x for x in R.get_core() or [] if x!=tgt]; cl2=[-x for x in core]+[N]; learned.append(cl2); S.add_clause(cl2); new=True
            if new: continue
            v=tuple(int(val(l)) for l in lits); got.append(v); done.add(v); S.add_clause([-l if x else l for l,x in zip(lits,v)])
            if not lits: break
        S.delete(); out.append(sorted(got))
    R.delete(); return out
if __name__=='__main__':
    i0,n=int(sys.argv[1]),int(sys.argv[2])
    for i,c in enumerate(cases()):
        if i%n!=i0: continue
        g=lists(c); print(key(*c),sum(1 for x in c[3] if x==0),'|'.join(' '.join(''.join(map(str,x)) for x in l) for l in g),flush=True)
