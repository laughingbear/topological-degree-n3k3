# certified-float lk code (batches 90-91, copied to ref/lk, unmodified): x, lk(P,AH), lk(P,AQ) of P(V;rho-1,rho),
# and x2 of the twist of P(V;n-rho,n-rho+1), V even, 2<=rho<=n/2.
import sys; sys.path.insert(0,'lk')
from lkw import screw, lk, x, x2, safe, Deg
Vmax=int(sys.argv[1]); bad=0; deg=0; cnt=0
for V in range(8,Vmax+1,2):
    n=V//2
    for rho in range(2,n//2+1):
        P=screw(V,rho-1,rho); H,Q=P.halves(); T=screw(V,n-rho,n-rho+1).twist(); TH,TQ=T.halves()
        vals=[safe(x,P),safe(lk,P,H.neg()),safe(lk,P,Q.neg()),safe(lk,T,TH.neg()),safe(lk,T,TQ.neg()),safe(x,screw(V,n-rho,n-rho+1))]
        cnt+=1
        if None in vals: deg+=1; print('DEG',V,rho,vals); continue
        exp=[rho*(rho-1)]*5+[(n-rho)*(n-rho+1)]
        if vals!=exp: bad+=1; print('MISMATCH',V,rho,vals,exp)
print('V=8..%d: %d cases, Deg %d, mismatches %d'%(Vmax,cnt,deg,bad))
