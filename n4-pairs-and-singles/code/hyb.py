# Hybrid accounting for L* (Theorem 12.1 + far singles). Pair rows: partner-averaged (12.1 Step 2, no potentials); single rows: fold-rule potential
# phi(r) = 1/2 if the twisted bracket r_v = chi^N(z-1, z, z+1, v) is positive, 0 otherwise (exact rate 1/2 per free step).
# Gadgets (relations (R)+GP on the window points, windows = piece +- 2), averaged over the 2 relative orders of the two pieces and the pair-internal orders:
#  SA(z, P): z-row slots with edge inside Win(P) (5) + phi(exit) - phi(entry)  +  P-rows' slots with edge inside Win(z) (2 x 4, partner-averaged).
#            baseline (1/2 per slot) 6.5 per ordering; the depth law needs <= 4.5 (2 units).
#  SS(z, z'): both single rows, 4 slots each with potentials; baseline 4; law needs <= 3 (1 unit).
# Values are printed as exact maxima of OBJ = 8 x (average over orderings of the gadget value), so per-ordering value = OBJ/8.
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from xmix import Enc, win
def addrel(E,W,useR,useGP):
    if useR:
        for Q in itertools.combinations(W,5): E.R(Q)
    if useGP:
        for S in itertools.combinations(W,6): E.gp(S)
def maximize(E,lits,const):
    """max of const + (number of true lits) -- lits may repeat (weights)"""
    lo,hi=0,len(lits)
    while lo<hi:
        mid=(lo+hi+1)//2; cnf=CardEnc.atleast(lits=lits,bound=mid,top_id=E.n,encoding=EncType.totalizer)
        S=Cadical153(bootstrap_with=E.cl+cnf.clauses); r=S.solve(); S.delete()
        if r: lo=mid
        else: hi=mid-1
    return const+lo
def single_row(E,z,other_win,N,w):
    """weighted literals for w*(sum of z-row slots over edges inside other_win) + w*(phi(exit)-phi(entry)) with phi in units of 1/2 -> returns (lits, const)"""
    V=E.V; ow=sorted(other_win, key=lambda v:(v-z)%V); lits=[]; const=0
    for v in ow[:-1]:
        p,m=E.slot(z,v,N); lits+= [p]*(2*w)+[-m]*(2*w); const-=2*w      # 2w*(p-m) = 2w*p + 2w*(1-m) - 2w
    r_in=E.lit(((z-1)%V,z,(z+1)%V,ow[0]),N); r_out=E.lit(((z-1)%V,z,(z+1)%V,ow[-1]),N)
    lits+=[r_out]*w+[-r_in]*w; const-=w                                   # w*([out+] - [in+]) = w*[out+] + w*[in-] - w
    return lits,const
def pair_rows(E,P,other_win,Nbase,w):
    V=E.V; lits=[]; const=0; ow=set(other_win)
    for first in (0,1):                                                   # internal order: P[first] listed first
        u0,u1=P[first],P[1-first]
        for u,N in ((u0,Nbase),(u1,tuple(sorted(Nbase+(u0,))))):
            for d in range(2,V-2):
                j=(u+d)%V
                if j in ow and (j+1)%V in ow:
                    p,m=E.slot(u,j,N); lits+=[p]*w+[-m]*w; const-=w
    return lits,const
def SA(V,z,P,useR=True,useGP=True):
    E=Enc(V); Wz=win((z,),V); WP=win(P,V); addrel(E,sorted(set(Wz)|set(WP)),useR,useGP); lits=[]; const=0
    for zfirst in (True,False):
        Nz=() if zfirst else tuple(sorted(P)); NP=(z,) if zfirst else ()
        l,c=single_row(E,z,WP,Nz,2); lits+=l; const+=c                  # weight 2 (= 2 x 1 for one z-row per piece order) ; partner avg needs x2 scale
        l,c=pair_rows(E,P,Wz,NP,2); lits+=l; const+=c                    # sum over 2 internal orders = 2 x average
    return maximize(E,lits,const)                                       # = 2 x sum over piece orders of per-order value... in units: see header
def SS(V,z,z2,useR=True,useGP=True):
    E=Enc(V); W1=win((z,),V); W2=win((z2,),V); addrel(E,sorted(set(W1)|set(W2)),useR,useGP); lits=[]; const=0
    for zfirst in (True,False):
        N1=() if zfirst else (z2,); N2=(z,) if zfirst else ()
        for u,ow,N in ((z,W2,N1),(z2,W1,N2)):
            l,c=single_row(E,u,ow,N,2); lits+=l; const+=c
    return maximize(E,lits,const)
if __name__=='__main__':
    V=int(sys.argv[1]) if len(sys.argv)>1 else 21
    for name,fn,args,need,base in (('SA',SA,(0,(9,10)),36,52),('SA*',SA,(0,(11,12)),36,52),('SS',SS,(0,10),24,32)):
        for useR,useGP in ((False,False),(True,False),(False,True),(True,True)):
            t=time.time(); mx=fn(V,*args,useR=useR,useGP=useGP)
            print(f'V={V} {name} {args} R={useR} GP={useGP}: max OBJ = {mx} (= {mx/8} per ordering); baseline {base} ({base/8}); law needs <= {need} ({need/8}) ({time.time()-t:.1f} s)',flush=True)
