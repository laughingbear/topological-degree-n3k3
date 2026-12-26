# as lp4, but the weight OM of a triangle that is not clean is a variable limited by the exact budget of a pair that is not clean
import sys,time,pickle,math
from lp4 import dp
import os
DELP=float(os.environ.get('DELP','1.5e-4'))
from lpdp import M,W
import highspy,numpy as np
U=70.0            # unit = 1/70
def budgets(S1,NEG):
    """rows: 4*OM <= cost - 8*S1 + al + be z + de (j-2) - [j=1] c0/2 + n*(2.5*U-NEG-4be)/4"""
    rows=[]
    for lv in (1,0):
        for a in range(5):
            c=1 if a==4 else 0      # c(T)=1 iff all four positive ; def=a-1-3c (a>=1), def(0): c=-1 -> 2
            de=0-1+3 if a==0 else a-1-3*c
            even=(lv+a)%2==0
            if (lv,a) in ((1,4),): continue
            z=4-a; cost=(de+(0.3 if even else 0))*U
            for j in range(1,5):
                nmin=max(0,z-j)
                if (lv,a)==(0,1):
                    # pattern (1): not clean only if a negative face lies in the surface
                    nmin=max(nmin,1)
                    if j==4: continue
                    s=0
                else: s=4*S1
                rows.append((cost-s,z,j,nmin,(lv,a)))
    return rows
class M5(M):
    def __init__(s,box,S1=1.0,NEG=24.0,fix=None):
        super().__init__(box); h=s.h; s.ix['OM']=h.getNumCol(); h.addVar(-1000,1000)
        for c,z,j,n,_ in budgets(S1,NEG):
            d={'OM':4.0,'al':-1.0,'be':-z+n*1.0,'de':-(j-2.0)}
            if j==1: d['c0']=.5
            d={k:v for k,v in d.items() if v}; s.row(d,ub=c+n*(2.5*U-NEG)/4)
        s.row({'be':4},ub=100)
        for k,v in (fix or {}).items(): h.changeColBounds(s.ix[k],v,v)
        # k=4: one tetrahedron, at least one triangle not clean, the others anything: added as rows
        import itertools
        for nu in range(1,5):
            for cb in itertools.combinations_with_replacement(('m','u'),4-nu):   # in a star of degree 4 every triangle is an ear
                d={'c0':-1.0,'OM':float(nu)}
                for x in cb: d[x]=d.get(x,0)+1
                s.row(d,lb=0)
    def star5(s,fe,nd,DM):
        D=sum(a*b for a,b in zip(nd,DM)); key=(tuple(fe),D)
        if key in s.rows: return False
        n=max(1,sum(fe)/10); s.rows[key]=1; d={'c0':-1/n}; d.update({w:x/n for w,x in zip(W,fe) if x})
        if fe[10]: d['OM']=fe[10]/n
        s.row(d,lb=(-D+DELP*sum(fe))/n); return True
def loop(pat,DM=(1,2,3),box=60,scale=2000,tmax=1500,m=None,tolr=0.02,verbose=10,want=16,maxd=None,**kw):
    m=m or M5(box,**kw); t0=time.time(); it=0
    while time.time()-t0<tmax:
        x=m.solve(); it+=1; tol=max(2,int(scale*abs(x['eps'])*tolr)+12)
        st,fin=dp(pat,x,DM,x['OM'],scale,want=want,stop=-tol); add=sum(m.star5(fe,nd,DM) for k,F,nd,fe,tr in st)
        if it%verbose==1 or not add: print('it',it,'eps %.5f'%x['eps'],'OM %.3f'%x['OM'],fin,'new',add,'%.0fs'%(time.time()-t0),flush=True)
        if not add: return x,m,True
    return x,m,False
if __name__=='__main__':
    x,m,ok=loop(sys.argv[1],tmax=float(sys.argv[2])); print(ok,{k:round(v,4) for k,v in x.items()}); pickle.dump((x,list(m.rows)),open('x5.pkl','wb'))
