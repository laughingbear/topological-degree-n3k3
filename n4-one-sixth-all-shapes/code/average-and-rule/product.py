"""Product rule: orientation of 5 points = product of the signs of the five 4x4 determinants of their vectors
(equivalently: an odd number of the five face signs is positive). Tests:
 A) how many sign patterns on n corners obey it for ALL 5-subsets, up to flipping vectors and renaming corners;
 B) can the pieces near 1/6 obey the rule of P692 AND the product rule for all 5-subsets of the piece?"""
import sys; sys.path.insert(0,"/home/claude/round-15")
from patch import *
def prod_rule(p,pts=None):
    for S in comb(range(p.N) if pts is None else pts,5):
        L=[p.C[S[:k]+S[k+1:]] for k in range(5)]+[p.P[S]]
        for sg in itertools.product((1,-1),repeat=6):
            q=1
            for x in sg:q*=x
            if q==-1: p.cl.append([-x*y for x,y in zip(sg,L)])
if __name__=='__main__':
    if sys.argv[1]=='B':
        R=int(sys.argv[2])
        for a in sys.argv[3:]:
            n,nz=map(int,a.split('+')); p=Patch(n,nz); p.build(R); p.ufacets(); p.edges_rule(); p.all_edges(); prod_rule(p)
            r,m,t=p.solve([[p.G[R][(0,1,2,3)]]]); print('product rule everywhere: radius',R,'corners',n,'+',nz,'SAT' if r else 'UNSAT',round(t,1),flush=True)
    else:
        for n in map(int,sys.argv[2:]):
            p=Patch(n,0); prod_rule(p)
            cl=p.cl+[[p.C[(0,1,2,i)]] for i in range(3,n)]+[[p.C[(0,1,3,4)]],[p.C[(0,2,3,4)]],[p.C[(1,2,3,4)]]] # flips of vectors + one mirror: normalise
            # number of solutions of C (P follows), counted by blocking clauses, then classes under renaming
            sols=[]; vs=list(p.C.items())
            with Solver('cadical153',bootstrap_with=cl) as S:
                while S.solve():
                    m=set(S.get_model()); s=tuple(1 if v in m else -1 for _,v in vs); sols.append(s); S.add_clause([-v*x for (_,v),x in zip(vs,s)])
                    if len(sols)>=20000: break
            print('n',n,'normalised sign patterns obeying the product rule for all 5-subsets:',len(sols),flush=True)
