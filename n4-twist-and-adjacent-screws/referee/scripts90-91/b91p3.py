import sys, json; sys.path.insert(0,'/home/claude/review90/rev')
import lkw
from lkw import screw, safe
from crit import crit, _meets
rows=json.load(open('b91scan.json'))
print('DEG (not certified disjoint, non-coincident):',[(R['V'],R['r'],R['s']) for R in rows if R['x'] is None and not R['coinc']])
# P3 claimed formula vs brute force
bad=[];hold={}
for V in range(8,81,2):
    n=V//2
    for rho in range(2,n):
        if not 2*rho<n: continue
        u0=(-n)%rho
        claim=(rho-1)*u0 < n-2*rho*rho+3*rho
        app,ok=crit(V,rho,rho-1,'x2')
        if not app: bad.append((V,rho,'inapplicable')); continue
        if claim!=ok: bad.append((V,rho,claim,ok))
        if n>=3*rho*rho-5*rho+2 and not ok: bad.append(('suff',V,rho))
        if n<=2*rho*rho-3*rho and ok: bad.append(('nec',V,rho))
        hold.setdefault(rho,[]).append((n,ok))
print('P3 formula mismatches vs crit.py (V<=80):',bad)
for rho in (3,4): print(' rho',rho,'holds for n =',[n for n,ok in hold[rho] if ok])
# x2 on P(V;rho,rho-1) where criterion fails/holds, V<=40 (exact)
out=[]
for V in range(8,41,2):
    n=V//2
    for rho in range(2,n):
        if not 2*rho<n: continue
        v=safe(lkw.x2,screw(V,rho,rho-1)); ok=crit(V,rho,rho-1,'x2')[1]
        out.append((V,rho,ok,v,2*rho*(rho-1)))
print('x2(P(V;rho,rho-1)) != 2rho(rho-1):',[o for o in out if o[3]!=o[4]], ' total',len(out),' crit-fail cases',sum(1 for o in out if not o[2]))
# Gamma_k* m=2 interior double overlap ; Gamma_k x part (i) coord k overlaps at m=2 mod 4
for k in range(3,11):
    V=4*k; a,b=-k,-(k-1)
    m2=_meets(V,a,2,1,2) and _meets(V,b,2,1,2)
    ci=all(_meets(V,k,m,1,1) for m in range(2,V,4))
    G=screw(V,k,k+1); Gs=G.twist()
    print('k',k,'Gk* m=2 double overlap',m2,'| coord k overlaps all m=2mod4',ci,'| x(Gk)=',safe(lkw.x,G),'k(k+1)=',k*(k+1),
          'x2(Gk*)=',safe(lkw.x2,Gs),'2k(k-1)=',2*k*(k-1),'x(Gk*)=',safe(lkw.x,Gs))
