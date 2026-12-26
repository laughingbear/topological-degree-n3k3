# Lemmas V,W,V',W' from raw data, own program. d=(z1,z2,x,chi): value at corner = z1*u1+z2*u2 - x-part ; hubs x*t-chi
from z3 import *
import time
def run(name,drop=None):
    s=SolverFor("QF_NRA"); s.set("timeout",120000)
    p1,p2,q1,q2,p3,p4,q3,q4=Reals('p1 p2 q1 q2 p3 p4 q3 q4'); r1,r2,r3,r4=Reals('r1 r2 r3 r4')
    e,A,B,O,a=Reals('e A B O a')
    s.add(p1>0,p2>0,q1>0,q2>0,p1*q2-p2*q1>0)
    C={"p'":(1,0,0,0),"q'":(0,1,0,0),'p':(p1,-p2,p3,p4),'q':(-q1,q2,q3,q4),'r':(r1,r2,r3,r4)}
    order={'V':[A,O,e,a,B],'W':[B,a,e,O,A],"V'":[A,a,e,O,B],"W'":[B,O,e,a,A]}[name]
    for i in range(4): s.add(order[i]<order[i+1])
    pos={id(x):i for i,x in enumerate(order)}
    own="p'" if name in 'VW' and len(name)==1 else "q'"
    M={'e':(e,['p','q']),'A':(A,["p'",'q']),'B':(B,['p',"q'"]),'O':(O,["p'","q'"]),'a':(a,[own,'r'])}
    val=lambda d,c:sum(x*y for x,y in zip(d,C[c]))
    hv=lambda d,t:d[2]+t*d[3]
    def cond(d,m1,m2):
        (t1,c1),(t2,c2)=M[m1],M[m2]; s.add(hv(d,t1)<0,hv(d,t2)>0)
        for c in c1: s.add(val(d,c)==0 if c in c2 else val(d,c)<0)
        for c in c2:
            if c not in c1: s.add(val(d,c)>0)
    D=lambda n:Reals(' '.join(f'{n}{i}' for i in range(4)))
    tri=sorted(['O','e','a'],key=lambda m:pos[id(M[m][0])])
    d12,d23=D('x'),D('y'); cond(d12,tri[0],tri[1]); cond(d23,tri[1],tri[2])
    d13=[x+y for x,y in zip(d12,d23)] if drop!='circle' else D('z')
    cond(d13,tri[0],tri[2])
    for k,pr in enumerate([('A','O'),('a','B')] if own=="p'" else [('B','O'),('a','A')]):
        if drop==k: continue
        m=sorted(pr,key=lambda m:pos[id(M[m][0])]); cond(D('v'+str(k)),*m)
    t0=time.time(); print(name,'drop',drop,s.check(),round(time.time()-t0,1),flush=True)
for n in("V","W","V'","W'"): run(n)
for dr in(0,1,'circle'): run('V',dr)
