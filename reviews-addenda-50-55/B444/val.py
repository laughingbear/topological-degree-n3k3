# validation of the sign model on real point sets
import numpy as np, itertools, sys, random
from z3 import *
import sat,std,opt
def fix(Mo,pb,pc,ta):   # pb[j]=(x0,x1,x2,x3) etc; returns list of literal equalities from true geometry
    def H(j,k,tau):
        (a,h),(b,g)=[(p[2]/p[3],(p[1]-tau*p[0])/p[3]) for p in (pb[j],pc[k])]
        return (h*b-g*a)/(b-a)
    def O(g,i,t):
        P=[pb,pc][g=='c'];tau=ta[i];q=sorted((P[x][2]/P[x][3],(P[x][1]-tau*P[x][0])/P[x][3]) for x in t)
        return (q[1][1]-q[0][1])*(q[2][0]-q[0][0])<(q[2][1]-q[0][1])*(q[1][0]-q[0][0])
    out=[]
    I=Mo.I
    for i,i2 in itertools.permutations(I,2): out.append(Mo.o('T',i,i2)==bool(ta[i]<ta[i2]))
    px=lambda p:abs(p[2]/p[3])
    for j,j2 in itertools.permutations(range(Mo.p),2): out.append(Mo.o('B',j,j2)==bool(px(pb[j])<px(pb[j2])))
    for j,j2 in itertools.permutations(range(Mo.m),2): out.append(Mo.o('C',j,j2)==bool(px(pc[j])<px(pc[j2])))
    for i in I:
        for j in range(Mo.p):
            for k,k2 in itertools.combinations(range(Mo.m),2): out.append(Mo.row(i,j,k,k2)==bool(H(j,k,ta[i])<H(j,k2,ta[i])))
        for k in range(Mo.m):
            for j,j2 in itertools.combinations(range(Mo.p),2): out.append(Mo.col(i,k,j,j2)==bool(H(j,k,ta[i])<H(j2,k,ta[i])))
        for g,n in (('b',Mo.p),('c',Mo.m)):
            for t in itertools.combinations(range(n),3): out.append(Mo.v('O',g,i,*t)==bool(O(g,i,t)))
    return out
class Geo(sat.Mod):
    def pairs(S): pass
class Pairs(sat.Mod): pass
if __name__=='__main__':
    # A. real circle-free sets must satisfy everything
    for f,p,m,kind in (('std-hub-3-3',3,3,'hub'),('std-all-3-3',3,3,'all'),('std-all-4-4',4,4,'all'),('std-grid-2-4',2,4,'grid')):
        try: X=np.load(f+'.npy')
        except Exception as e: print(f,'missing');continue
        lab,mem=std.fam(std.cellsof(kind,p,m))
        hub=(lambda r,s:r-s) if kind=='grid' else ((lambda r,s:'*' if r==s else 'h%d%d'%(r,s)) if kind=='hub' else (lambda r,s:'h%d%d'%(r,s)))
        inv={}
        for (g,i),q in lab.items():
            if g=='a': inv[i if kind=='grid' or i=='*' else 'h%d%d'%i]=X[q,1]/X[q,0]
        Mo=sat.Mod(p,m,hub=hub)
        L=fix(Mo,[X[lab[('b',j)]] for j in range(p)],[X[lab[('c',k)]] for k in range(m)],inv)
        Mo.s.add(L);print(f,'model accepts the real set:',Mo.s.check(),flush=True)
    # B. geometry axioms on random sets
    rng=np.random.default_rng(1);Mo=Geo(3,3,useJ=False,useK=False);bad=0
    for it in range(150):
        pb=[np.array([*rng.normal(size=2),-rng.random(),rng.random()+.1]) for _ in range(3)]
        pc=[np.array([*rng.normal(size=2),rng.random(),rng.random()+.1]) for _ in range(3)]
        ta={i:rng.normal() for i in Mo.I}
        Mo.s.push();Mo.s.add(fix(Mo,pb,pc,ta));bad+=Mo.s.check()!=sat_ if False else str(Mo.s.check())!='sat';Mo.s.pop()
    print('random sets rejected by the geometry axioms:',bad,'of 150')
