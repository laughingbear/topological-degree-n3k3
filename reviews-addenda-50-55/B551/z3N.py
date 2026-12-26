# Lemma N with everything unknown, from PAIR WITNESSES only (own set-up; no Phi, no R2 used).
# Frame: a corner is a line W.u = a(tau)=tau*c3-c4 ; u_p'=(1,0), u_q'=(0,1), a_p'=a_q'=0 (shear), p=(p1,-p2), q=(-q1,q2), all >0
# half-plane: p,p',q',q in this order within < 180 degrees  <=> p1*q2 - p2*q1 > 0.
from z3 import *
import sys,time
def run(case,hubsP,hubsQ,extra=()):
    s=SolverFor("QF_NRA"); s.set("timeout",100000)
    p1,p2,q1,q2,p3,p4,q3,q4=Reals('p1 p2 q1 q2 p3 p4 q3 q4'); e,A,B=Reals('e A B')
    s.add(p1>0,p2>0,q1>0,q2>0,p1*q2-p2*q1>0)
    C={"p'":((1,0),0,0),"q'":((0,1),0,0),'p':((p1,-p2),p3,p4),'q':((-q1,q2),q3,q4)}
    n=[0]
    def val(c,W,t): (a,b),c3,c4=C[c]; return W[0]*a+W[1]*b-(t*c3-c4)
    def pair(t1,cs1,t2,cs2):   # member 1 earlier
        n[0]+=1; W=Reals(f'Wa{n[0]} Wb{n[0]}'); t=Real(f't{n[0]}'); s.add(t1<t,t<t2)
        for c in cs1: s.add(val(c,W,t)==0 if c in cs2 else val(c,W,t)<0)
        for c in cs2:
            if c not in cs1: s.add(val(c,W,t)>0)
    P=[Real(f'g{i}') for i in range(3)]; Q=[Real(f'h{i}') for i in range(3)]
    lo,hi=(e,None)
    if case=='N2': s.add(e<A,e<B)
    else: s.add(e>A,e>B)
    # hub 0: in the gap next to e ; hub 1: other side of e ; hub 2: beyond B (p') / beyond A (q')
    def place(h,i,far):
        sg=1 if case=='N2' else -1
        lt=(lambda a,b:a<b) if sg==1 else (lambda a,b:a>b)
        if i==0: s.add(lt(e,h),lt(h,A),lt(h,B))
        if i==1: s.add(lt(h,e))
        if i==2: s.add(lt(far,h))
    M=[(e,['p','q']),(A,["p'",'q']),(B,['p',"q'"])]
    if 'eA' in extra or 1:
        pass
    H=[]
    for i in hubsP: place(P[i],i,B); H.append((P[i],["p'"]))
    for i in hubsQ: place(Q[i],i,A); H.append((Q[i],["q'"]))
    sg=case=='N2'
    def ordered(x,y,xfirst): pair(*x,*y) if xfirst else pair(*y,*x)
    # each hub member of p' against e and B ; of q' against e and A (position known from case)
    for (h,c),i in zip(H,list(hubsP)+list(hubsQ)):
        after_e=(i!=1); ordered(M[0],(h,c),after_e==sg)
        T=M[2] if c==["p'"] else M[1]
        beyond=(i==2); ordered(T,(h,c),beyond==sg)
    t0=time.time(); r=s.check(); print(case,"hubs of p'",hubsP,"hubs of q'",hubsQ,r,round(time.time()-t0,1),flush=True)
for case in('N2','N1'):
    run(case,(0,1,2),(0,1,2))
run('N2',(0,2),(0,1,2)); run('N2',(0,1,2),(0,2)); run('N2',(0,1),(0,1,2)); run('N2',(1,2),(0,1,2)); run('N2',(0,2),(0,2))
