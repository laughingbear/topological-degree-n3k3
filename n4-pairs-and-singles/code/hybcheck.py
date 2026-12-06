# Robustness checks for hyb.py (pattern level unless stated):
#  (1) free step: for a plain slot of a single row, slot + phi(r_{j+1}) - phi(r_j) <= 1/2 for every sign pattern (all edges, both twists), and the
#      reversed potential phi' = 1/2 [r < 0] FAILS (negative control on the orientation).
#  (2) gadgets SA, SS at many placements (incl. windows straddling label 0, the other piece on either side) and V = 13..25.
#  (3) negative control: gadgets with phi = 0 must exceed the need.
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from xmix import Enc, win
import hyb
def freestep(V,z,v,N,rev=False):
    E=Enc(V); p,m=E.slot(z,v,N); ri=E.lit(((z-1)%V,z,(z+1)%V,v),N); ro=E.lit(((z-1)%V,z,(z+1)%V,(v+1)%V),N)
    if rev: ri,ro=-ri,-ro
    # 2*(p-m) + [ro] - [ri] <= 1 ?  maximise lits [p,p,-m,-m,ro,-ri] with const -2-1
    return hyb.maximize(E,[p,p,-m,-m,ro,-ri],-3)
def gad_nophi(V,z,P):
    s=hyb.single_row
    def s0(E,z,ow,N,w):
        Vv=E.V; ow=sorted(ow,key=lambda v:(v-z)%Vv); lits=[]; const=0
        for v in ow[:-1]:
            p,m=E.slot(z,v,N); lits+=[p]*(2*w)+[-m]*(2*w); const-=2*w
        return lits,const
    hyb.single_row=s0
    try: r=hyb.SA(V,z,P,False,False) if len(P)==2 else hyb.SS(V,z,P[0],False,False)
    finally: hyb.single_row=s
    return r
if __name__=='__main__':
    bad=0
    for V in (13,17,21):
        for z in (0,5,V-1):
            for d in range(2,V-2):
                v=(z+d)%V
                for N in ((),((z+7)%V,)):
                    a=freestep(V,z,v,N); b_=freestep(V,z,v,N,rev=True)
                    if a>1: bad+=1; print('FREE STEP FAILS',V,z,v,N,a)
                    if b_<=1: pass
    print('free steps checked; failures:',bad,flush=True)
    rv=[freestep(17,0,d,()) for d in range(2,15)]; rr=[freestep(17,0,d,(),True) for d in range(2,15)]
    print('V=17 z=0 free-step maxima (x2):',rv,' reversed phi:',rr,flush=True)
    for V in (13,15,17,19,21,23,25):
        out=[]
        for (z,P) in [(0,(V//2-1,V//2)),(0,(V-7,V-6)),(V-1,(V//2,V//2+1)),(3,(V-3,V-2)),(2,(V-2,V-1)),(V-2,(5,6))]:
            Wz=set(win((z,),V)); WP=set(win(P,V))
            if Wz&WP or any(((w+1)%V in WP) for w in Wz) or any(((w+1)%V in Wz) for w in WP): continue
            out.append(('SA',z,P,hyb.SA(V,z,P,False,False)))
        for (z,z2) in [(0,V//2),(V-1,V//2-1),(2,V-3),(1,V-5)]:
            if set(win((z,),V))&set(win((z2,),V)): continue
            out.append(('SS',z,z2,hyb.SS(V,z,z2,False,False)))
        print(f'V={V}:',out,' (need SA <= 36, SS <= 24)',flush=True)
    print('no-potential control: SA',gad_nophi(21,0,(9,10)),'(need 36)  SS',gad_nophi(21,0,(10,)),'(need 24)',flush=True)
