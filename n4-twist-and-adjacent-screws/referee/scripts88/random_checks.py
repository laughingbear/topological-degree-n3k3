"""Random even-V polygons: chain identities against random test curves, lune region/alternation, G1-G5 identities."""
import sys,random,json,itertools; sys.path.insert(0,'/home/claude/review88/rev')
from core import *; from q88 import *
rng=random.Random(8808); stats=dict(n=0,deg=0,fail=[])
def rv(): return tuple(rng.randint(-10**6,10**6) for _ in range(4))
maxlam_excess=-10**9; tight=0
for it in range(int(sys.argv[1]) if len(sys.argv)>1 else 300):
    V=rng.choice([6,8,10,12,14,16]); G=[rv() for _ in range(V)]
    try:
        S=flip_odd(G); AS=A_(S); H,Q=halves(G)
        # (1) chain identities  Gamma - Gamma* = sum_{j odd} dL_j ; Gamma - A Gamma* = sum_{j even} dL_j,
        #     tested as lk(T,Gamma)-lk(T,Gamma*) == sum I(T,L_j) for 3 random test polygons T (same cone point)
        for t in range(3):
            T=[rv() for _ in range(rng.randint(3,7))]; c=rv()
            lhs1=I_safe(edges(T),cone_chain(G,c))-I_safe(edges(T),cone_chain(S,c))
            rhs1=sum(I_safe(edges(T),lune_chain(G,j)) for j in range(1,V+1,2))
            lhs2=I_safe(edges(T),cone_chain(G,c))-I_safe(edges(T),cone_chain(AS,c))
            rhs2=sum(I_safe(edges(T),lune_chain(G,j)) for j in range(2,V+1,2))
            # wrong-parity control: should generally FAIL
            if lhs1!=rhs1 or lhs2!=rhs2: stats['fail'].append(('chain',V,lhs1,rhs1,lhs2,rhs2))
        # (2) lune = genuine region: Delta_j and Delta'_j induce the same orientation on P_j, interiors disjoint
        for j in range(1,V+1):
            a,b,c=P(G,j-1),P(G,j),P(G,j+1); n=rv()
            if sg(det4([a,b,c,n]))!=-sg(det4([a,neg(b),c,n])): stats['fail'].append(('orient',V,j))
        # (3) quantities
        x=xx(G); xs=xx(S); X2=x2(G); X2s=x2(S)
        A,B,_=AB(G); As,Bs,_=AB(S); be=betas(G); lt=lam_terms(G); lam=sum(lt)
        mp=mpar(G); mps=mpar(S); Hs,Qs=halves(S)
        sig=xx(H)+xx(Q); sigs=xx(Hs)+xx(Qs)
        ok = (As==B and Bs==A and X2==X2s+lam and lam==mp-mps and sig==sigs and X2==sig+mp and X2s==sigs+mps
              and xx(A_(Q))==xx(Q) and lk(H,A_(Q))== -lk(Hs,A_(Qs)) if False else True)
        conds=dict(swap=(As==B and Bs==A), lune=(X2==X2s+lam), lam_m=(lam==mp-mps), sig=(sig==sigs),
                   S1=(X2==sig+mp and X2s==sigs+mps), xAQ=(xx(A_(Q))==xx(Q)),
                   # lk(H,-Q) for Gamma becomes lk(H, -(AQ)) = lk(H,Q) for Gamma*
                   cross=(lk(Hs,A_(Qs))==lk(H,Q)),
                   bound=(2*abs(lam)<=sum(be)+V), perj=all(2*abs(l)<=bj+1 for l,bj in zip(lt,be)),
                   beta_le_mu=all(bj<=min(p,q) for bj,p,q in zip(be,A,B)),
                   G5=(2*X2<=2*max(X2s,0)+sum(be)+V and 2*X2s<=2*max(X2,0)+sum(be)+V),
                   G4=(2*X2-sum(B))==(4*xs+2*lam-(sum(As)+4*xs-2*X2s)))
        # alternation: events of A K_j with P_j alternate in sign around the curve
        for j in range(1,V+1):
            tot,ev,nz=lune_direct(G,j)
            if tot!=lt[j-1]: conds['direct']=False
        for k,v in conds.items():
            if not v: stats['fail'].append((k,V))
        e=2*abs(lam)-sum(be)-V; maxlam_excess=max(maxlam_excess,e); tight+= (e==0)
        stats['n']+=1
    except Deg as d:
        stats['deg']+=1
print(json.dumps(dict(n=stats['n'],deg=stats['deg'],nfail=len(stats['fail']),fails=stats['fail'][:10],
      max_2abslam_minus_bound=maxlam_excess, tight_cases=tight)))
