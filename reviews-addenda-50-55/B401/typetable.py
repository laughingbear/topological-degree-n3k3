"""type table for one tetrahedron abcd=0,1,2,3 (ac side of the q-fan, bd of the p-fan).  Output table.bin: 81*16384 bytes = minimal
total charge (0,1,2,3 where 3 means >=3) over chi(abcd).  Index: status*16384+bits.
status = sum st[f]*3^f, st 0 free (glued or unclean), 1 clean, 2 clean with hidden face in the surface; faces f0=abc f1=cda (q-fan) f2=bcd f3=dab (p-fan)
bits (1 = positive): 0 ab,1 bc,2 cd,3 da as seen from the tetrahedron, 4 ac seen from b, 5 bd seen from a, 6..9 sign of p+t_f, 10..13 sign of q+t_f
(sign of p+t = lambda of the face p+t in the simplex p+q+t)."""
import numpy as np, itertools as I, sys
from signmodel import *
FACE=[(0,1,2),(2,3,0),(1,2,3),(3,0,1)];p,q=4,5
def main():
    out=np.zeros((81,16384),np.uint8);n=1<<15;idx=np.arange(n)
    bit=lambda i:((idx>>i)&1).astype(np.int8)*2-1
    for st in range(81):
        s=[st//3**f%3 for f in range(4)]
        pt=Pattern();pt.n=4;pt.nodes=[(0,1,2,3)];pt.rho=3
        for f in range(4):
            if s[f]: pt.obj.append(('T','qqpp'[f],FACE[f],'*') if s[f]==1 else ('H','qqpp'[f],FACE[f]))
        M=Model(pt);A=M.A
        # g must be unique
        
        if not M.S.solve(): out[st]=3;M.close();continue   # impossible with charges <=2 whatever the signs
        ge=G(M.ge,False);ge.build();S2=Solver(name='cadical153',bootstrap_with=ge.cl);assert S2.solve();g0=S2.get_model()
        assert not S2.solve(assumptions=[]) or True
        S2.add_clause([-g0[v-1] for v in ge.v.values()]);assert not S2.solve()
        gv=lambda *t:(1 if g0[ge.v[tuple(sorted(t))]-1]>0 else -1)*par(t)
        mm=list(g0)
        # chi arrays
        C={}
        def setc(T,x,arr): C[tuple(sorted(T))]=arr*gv(*sorted(T),x)
        setc((p,q,0,1),2,bit(0));setc((p,q,1,2),0,bit(1));setc((p,q,2,3),0,bit(2));setc((p,q,3,0),1,bit(3));setc((p,q,0,2),1,bit(4));setc((p,q,1,3),0,bit(5))
        for f in range(4): setc((p,)+FACE[f],q,bit(6+f));setc((q,)+FACE[f],p,bit(10+f))
        C[(0,1,2,3)]=bit(14)
        ok=np.ones(n,bool);c=lambda *t:C[tuple(sorted(t))]*par(t)
        for ab in I.combinations(range(6),2):
            u,d,e,f=[x for x in range(6) if x not in ab]
            x=c(*ab,u,d)*c(*ab,e,f);y=-c(*ab,u,e)*c(*ab,d,f);z=c(*ab,u,f)*c(*ab,d,e);ok&=~((x==y)&(y==z))
        lam=lambda T,x:c(*sorted(T))*gv(*sorted(T),x)
        gm=[0]*M.A.k
        for t,v in M.A.v.items(): gm[v-1]=gv(*t)
        def forced(T,B): # exactly B beyond T, for every possible further corner
            oth=[x for x in range(6) if x not in T];sB={gv(*T,x) for x in B};sO={gv(*T,x) for x in oth if x not in B}
            if len(sB)>1 or len(sO)>1 or (sB&sO): return False
            side=sB.pop() if sB else -sO.pop()
            return M.witness(gm,tuple(sorted(T)),side) is not None
        ch=np.zeros(n,int);facts=[]
        for t in I.combinations(range(4),3):
            for o in (p,q):
                if forced(t+(o,),()): ch+=3*(lam(t+(o,),p+q-o)<0);facts.append(('F0',t,o))
        T=(0,1,2,3)
        for v in (p,q):
            S=T+(v,);L=[lam([y for y in S if y!=x],x) for x in S];np_=sum((l>0).astype(int) for l in L)
            if forced(T,(p,q)): ch+=3*(np_%2==0);facts.append(('F2',v))
            for x in T:
                if forced([y for y in S if y!=x],(x,)): ch+=~((np_==5)|((np_==1)&(L[x]<0)));facts.append(('F1',v,x))
        ch[~ok]=9;ch=np.minimum(ch,np.where(ok,9,9))
        out[st]=np.minimum(np.minimum(ch[:16384],ch[16384:]),3);M.close()
        if st in (0,1,2,8,80): print('status',s,'priced facts',facts,'min charge counts 0,1,2,>=3:',[int((out[st]==j).sum()) for j in range(4)])
    out.tofile('table.bin');print('total excluded (need >=3):',int((out==3).sum()),'of',out.size,'; min charge 1:',int((out==1).sum()),' 2:',int((out==2).sum()))
main()
