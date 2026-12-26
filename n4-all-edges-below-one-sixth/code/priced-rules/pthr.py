# which classes (level, roles of the two ends) of broken pairs does each pattern need? sat.Model with rules only from allowed classes
import sys,itertools,time
import sat
from itertools import combinations
class PM(sat.Model):
    def __init__(s,P,allow,full=True):
        s.allow=allow; super().__init__(P,False,full)
    def rules(self,T,sg):
        """allow(L,cp,cq): bool. L exact number of named corners beyond"""
        L=self.L; nm=self.named; out=[]
        N=L.N(T,sg); oth=[v for v in nm if v not in T]
        b={v:sg*L.chi(*T,v) for v in oth}
        tp,tq=0 in T,1 in T
        # (i) surface tetrahedra
        rn=('T' if tp else 'O')+('T' if tq else 'O')
        if (tp or tq) and not(tp and tq and T not in self.free4) and self.allow(0,*rn):
            out.append([-N]+[b[v] for v in oth]+[sg*L.s(*T)])
        for v in oth:
            Fs=[tuple(y for y in T+(v,) if y!=x) for x in T]
            cc=[sg*sat.psign(tuple(Fx)+(x,))*sat.psign(tuple(T)+(v,)) for x,Fx in zip(T,Fs)]
            mu=[-sg*L.s(*T)]+[-c*L.s(*Fx) for c,Fx in zip(cc,Fs)]
            ro=[x for x in oth if x!=v]
            for r in range(len(ro)+1):
                for X in combinations(ro,r):
                    B=(v,)+X; lev=len(B)
                    role=lambda x:'T' if x in T else 'v' if x==v else 'B' if x in B else 'O'
                    a,d=role(0),role(1)
                    if a=='O' and d=='O': continue
                    if not self.allow(lev,a,d): continue
                    cond=[-N,-b[v]]+[-b[x] for x in X]+[b[x] for x in ro if x not in X]
                    for e in itertools.product((1,-1),repeat=5):
                        pr=e[0]*e[1]*e[2]*e[3]*e[4]
                        if pr>0 and not(lev==1 and not(e.count(1)==5 or (e.count(1)==1 and e[0]==-1))): continue
                        out.append(cond+[-z*m for z,m in zip(e,mu)])
        return out
def test(P,allow,tmax=120,full=True):
    return PM(P,allow,full).run(tmax)
CL={}
for lm in (2,3,4,5,6):
    CL['both%d'%lm]=(lambda lm:lambda L,a,d:L<=lm and 'O' not in(a,d))(lm)
    CL['beyond%d'%lm]=(lambda lm:lambda L,a,d:L<=lm and (L<=1 and 'O' not in (a,d) or (a in'vB' and d in 'vB')))(lm)
    CL['any%d'%lm]=(lambda lm:lambda L,a,d:L<=lm)(lm)
NAMES=['beyond2','both2','any2','beyond3','both3','any3','beyond4','both4','any4','both5','any5','any6']
PS=[]
def f(i):
    for n in NAMES:
        t=time.time(); r=test(PS[i],CL[n])
        if r!='POSSIBLE': return i,n,r,time.time()-t
    return i,None,'POSSIBLE',0
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    PS+=sat.read(sys.argv[1])
    import collections
    C=collections.Counter()
    with ProcessPoolExecutor(2) as ex:
        for i,n,r,t in ex.map(f,range(len(PS))):
            C[n]+=1; print(PS[i].idx,PS[i].n,len(PS[i].tets),n,r,'%.1fs'%t,flush=True)
    print(C)
