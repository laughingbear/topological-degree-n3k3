import sys,time
from z3 import *
from ht import fams
def heights(F,M,m,tl=60):
    q=4*(M+m);s=SolverFor('QF_LRA');s.set('timeout',int(tl*1000));V={}
    for a,b in F:
        i=a-b
        V['A',i]=(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1);V['B',a]=(q,-(M+a)*q,0,q**(2*a));V['C',b]=(1,M+b,q**(2*b),0)
    h={p:Real('h%s%d'%p) for p in V};Y=[]
    for t,(a,b) in enumerate(F):
        y=[Real(f'y{t}_{r}') for r in range(4)];T={('A',a-b),('B',a),('C',b)};Y.append(y)
        for p,v in V.items():
            e=Sum([y[r]*v[r] for r in range(4) if v[r]]);s.add(e==h[p] if p in T else e<h[p])
    r=s.check()
    if r==sat: # independent exact check of the model
        from fractions import Fraction as Fr
        mo=s.model();g=lambda x:Fr(mo.eval(x,model_completion=True).as_string())
        H={p:g(h[p]) for p in V};YY=[[g(x) for x in y] for y in Y]
        for (a,b),y in zip(F,YY):
            T={('A',a-b),('B',a),('C',b)}
            for p,v in V.items():
                e=sum(c*d for c,d in zip(y,v));assert (e==H[p]) if p in T else e<H[p]
    return str(r)
if __name__=='__main__':
    for m in map(int,sys.argv[3:]):
        for s,F in fams(m,0.4,range(1,int(sys.argv[2])+1)):
            t0=time.time();print('m',m,'seed',s,'size',len(F),'common heights',heights(F,1,m,float(sys.argv[1])),'%.1fs'%(time.time()-t0),flush=True)
