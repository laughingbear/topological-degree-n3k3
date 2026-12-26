# (i) nine hubs, controls with the full order rule; (ii) the real nine-member family (own hub each) under the full order rule; (iii) free charts, nine hubs, relations on <=3 hubs, weak rule
from chk import *
from t5 import order
import gc
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    import t3
A,B,X,mem,h=t3.load('slot_3_3_v1noslots',3,3);o=sorted(h);cuts=[(o[2]+o[3])/2,(o[5]+o[6])/2];sl=[sum(q>c for c in cuts) for q in h]
P=[(a,3+(k-a)%3,6+3*k+a,k) for k in range(3) for a in range(3)]
for bent in(0,1):
    m=Model(9,2,bent);G=m.gp(2);f=lambda mm:[c for t in mm for c in m.member(*t)+order(m,*t)]
    print('bent' if bent else 'straight','six members of slots 1,2, full order rule:',solve(G+f(P[:6]))[0])
    for i in range(9):print('   member',i,'left out:',solve(G+f(P[:i]+P[i+1:]))[0],flush=True)
    if bent:
        val,err=chirotope(m,A+B+X+helpers(cuts));assert not err;ass=[k*z for k,z in val.items()]
        print('real nine members, true slots:',solve(G+f([(a,3+b,6+x,s) for (a,b,x),s in zip(mem,sl)]),assume=ass)[0],'| against the slot pattern:',solve(G+f(P),assume=ass)[0],flush=True)
    del G;gc.collect()
for bent in(0,1):
    m=Model(9,2,bent);S=Solver(name='cadical153');G=m.gp(3);S.append_formula(G);del G;gc.collect()
    S.append_formula([c for t in P for c in m.member(*t,charts=(1,-1))]);t=time.time();r=S.solve()
    print('bent' if bent else 'straight','nine hubs, chart of each member free:','POSSIBLE for the signs' if r else 'IMPOSSIBLE',f'{time.time()-t:.0f}s',flush=True);S.delete()
