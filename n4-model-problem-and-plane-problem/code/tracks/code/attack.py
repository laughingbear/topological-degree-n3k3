"""(1) random (+) rays: each broken rule names members; exact LP (points, heights free) must say these members never go together.
(2) P822's rays: which kind of rule breaks?"""
import random,sys,time; from fractions import Fraction as F; from om2 import *; from gate import signs; from lp import T,track
K,R=4,3; o=OM(K,R); rn=random.Random(11); t0=time.time(); tot=wrong=0; kinds={2:0,3:0}; nc=0
def viol(rays):
    M,bad,r=signs(o,rays); assert bad==0 and r
    return M,o.violated(M,99)
def members(E,w,M):   # for each part all members allowed by the signs
    G=lambda i,j:o.sgn(o.gale(E,i,j),M); out=[]
    for c,g in w:
        L=[]
        for m in o.mem:
            v=[G(c,r)*g for r in range(6) if E[r] not in m]
            if min(v)>=0 and max(v)>0: L.append(m)
        out.append(L)
    return out
while time.time()-t0<60:
    s=rn.choice([.3,1,3]); e=lambda:F(round(1000*2.718281828**rn.gauss(0,s))+1,1000)
    P=[[e(),e()] for _ in range(K)];Q=[[e(),-e()] for _ in range(K+R-1)];H=[e() for _ in range(R)]
    try: M,v=viol([p+[-1,0] for p in P]+[q+[0,-1] for q in Q]+[[0,0,-1,-t] for t in H])
    except AssertionError: continue
    A=T(P,Q,H,track(K,R,[0,1,2])); nc+=1
    for _,E,w in rn.sample(v,min(len(v),40)):
        L=members(E,w,M); assert all(L); ms={rn.choice(l) for l in L}; idx=[(m[0],m[1]-K,m[2]-K-(K+R-1)) for m in ms]
        tot+=1; kinds[len(w)]+=1; wrong+=A.ok(idx)
print('(1) configurations',nc,'rule uses tested',tot,'pairs / triples',kinds,'where the exact LP disagrees:',wrong,flush=True)
q=100
for name,Pf in (('constant',lambda j:F(1)+F(j,1000)),('growing',lambda j:F(1+j)),('falling',lambda j:F(20,1+j))):
    b=lambda j:F(q)**(2*j-1)/Pf(j); be=lambda j:1/Pf(j); c=lambda k:F(q)**(2*k)/Pf(k); ga=lambda k:1/Pf(k)
    J=[K-1-i for i in range(K)]          # p_i = B_(K-1-i), hub x: j-k = x-(something), q_(i+x) = C with k = j - (hub index)
    P=[[be(j)/b(j),1/b(j)] for j in J]; Q=[[ga(k)/c(k),-1/c(k)] for k in [K-1-l for l in range(K+R-1)]]; H=[1/F(q)**(2*x) for x in range(R)]
    M,v=viol([p+[-1,0] for p in P]+[z+[0,-1] for z in Q]+[[0,0,-1,-t] for t in H])
    ms=track(K,R,[0,1,2]); A=T(P,Q,H,ms); import itertools
    print('(2) P822 rays,',name,': pair rules broken',sum(len(w)==2 for _,_,w in v),'three-member rules broken',sum(len(w)==3 for _,_,w in v),'| exact LP: crossing pairs',sum(not A.ok(x) for x in itertools.combinations(ms,2)),'all together',A.ok(ms),flush=True)
