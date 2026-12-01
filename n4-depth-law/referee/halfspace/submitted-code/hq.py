# (H) test for one h:  usage hq.py V h K  -> is "some pair (a,b) has smaller side <= h  and  M_4(0) >= K" satisfiable?
# (H) predicts SAT at K = f(h) = h(2b+1-h)/2 and UNSAT at K = f(h)+1.   Needs qb.py (in logs/qsum/) and python-sat.
import sys,time,itertools
from qb import *
V=int(sys.argv[1]); h=int(sys.argv[2]); K=int(sys.argv[3]); b=(V-3)//2; n3=V-3; q=n3-2*h
E=Enc(V,stair(V),True)
P4=[];N4=[]
for G,sG,_,_,e,f in E.info: P4.append(E.AND([sG,f])); N4.append(E.AND([-sG,e]))
pts=list(range(1,V)); cl=[]; top=E.top; sels=[]
for a,bb in itertools.combinations(pts,2):
    for sign in (1,-1):
        lits=[sign*E.chi((0,a,bb,c)) for c in pts if c not in (a,bb)]
        need=(q+n3+1)//2
        top+=1; s=top; sels.append(s)
        c=CardEnc.atleast(lits=lits,bound=need,top_id=top,encoding=EncType.totalizer)
        cl+=[[-s]+cc for cc in c.clauses]; top=max(top,c.nv)
cl.append(sels)
lits=P4+[-m for m in N4]; bnd=K+len(N4)
c=CardEnc.atleast(lits=lits,bound=bnd,top_id=top,encoding=EncType.totalizer); cl+=c.clauses
t=time.time(); S=Cadical153(bootstrap_with=E.cl); S.append_formula(cl); r=S.solve(); S.delete()
f=h*(2*b+1-h)//2
print(f"V={V} b={b} h<={h}: M_4>={K} {'SAT' if r else 'UNSAT'}  [(H) bound f(h)={f}: {'consistent' if (r and K<=f) or ((not r) and K>f) else 'CONTRADICTS (H)' if (r and K>f) else 'below bound unexpectedly UNSAT'}] ({time.time()-t:.0f}s)",flush=True)
