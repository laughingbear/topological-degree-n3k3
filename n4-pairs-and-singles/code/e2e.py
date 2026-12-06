# End-to-end check of Theorem L*: max over sign functions of the AVERAGE over all pair-together orderings of the Lemma M ordering sum (fan side +1),
# for U = singles + adjacent pairs with gaps >= 4.  Claim (hybrid accounting): average <= f_b(h) - k, given (R)+GP on the union of every two pair windows
# (Lemma 12.2's hypothesis); with k <= 1 no relation is needed.
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from xmix import Enc, win
def orderings(pieces):
    out=[]
    for po in itertools.permutations(pieces):
        for ints in itertools.product(*[list(itertools.permutations(p)) for p in po]):
            out.append(tuple(x for p in ints for x in p))
    return out
def run(V,pieces,rel):
    E=Enc(V); pairs=[p for p in pieces if len(p)==2]
    if rel:
        done5=set(); done6=set()
        for A,B in itertools.combinations(pairs,2):
            W=sorted(set(win(A,V))|set(win(B,V)))
            for Q in itertools.combinations(W,5):
                if Q not in done5: done5.add(Q); E.R(Q)
            for Q in itertools.combinations(W,6):
                if Q not in done6: done6.add(Q); E.gp(Q)
    ords=orderings(pieces); lits=[]; nm=0
    for o in ords:
        for i,u in enumerate(o):
            N=tuple(sorted(o[:i]))
            for d in range(2,V-2):
                p,m=E.slot(u,(u+d)%V,N); lits+=[p,-m]; nm+=1
    b=(V-3)//2; h=sum(len(p) for p in pieces); k=len(pairs); f=h*b-h*(h-1)//2
    target=len(ords)*(f-k)
    def sat(K):
        cnf=CardEnc.atleast(lits=lits,bound=K+nm,top_id=E.n,encoding=EncType.totalizer)
        S=Cadical153(bootstrap_with=E.cl+cnf.clauses); r=S.solve(); S.delete(); return r
    above=sat(target+1); at=sat(target)
    return len(ords),f,k,target,above,at
if __name__=='__main__':
    for V,pieces,rel in [(17,((0,),(5,6),(11,)),False),(15,((0,),(5,6)),False),(17,((0,),(5,),(10,11)),False),
                         (21,((0,),(5,6),(11,12)),True),(21,((0,),(5,6),(11,12)),False),(23,((0,),(5,6),(11,),(16,17)),True)]:
        t=time.time(); no,f,k,T,ab,at=run(V,pieces,rel)
        print(f'V={V} pieces={pieces} relations(AA windows)={rel}: orderings {no}, f_b(h) = {f}, k = {k}; '
              f'average > f-k possible: {ab}; average = f-k attainable: {at}  ({time.time()-t:.0f} s)',flush=True)
