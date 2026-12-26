# own limit check: Delta(labels)=prod_i G_i(d/dt_i) Vandermonde ; G=exp(sD)(1+aD^2+bD^3+c'D^4)
import sympy as sp, sys
from sympy import Rational as Q
from itertools import product
from comb import REM,ADD
s,a,b=Q(2494,10000),Q(756,10000),Q(-135,10000)
c1=Q(-290,10000) if len(sys.argv)<2 or sys.argv[1]=='A' else Q(-319,10000)+a*a/2
T=sp.symbols('t0:5')
def Delta(n,par):
    P=sp.Integer(1)
    for j in range(n):
        for i in range(j): P*=(T[j]-T[i])
    P=sp.Poly(sp.expand(P),*T[:n])
    for i in range(n):
        if par[i]:
            P=P+a*P.diff((T[i],2))+b*P.diff((T[i],3))+c1*P.diff((T[i],4))
            P=sp.Poly(sp.expand(P.as_expr().subs(T[i],T[i]+s)),*T[:n])
    return P
from functools import lru_cache
cache=lru_cache(None)(Delta)
g,w=sp.symbols('g w')
def val(labs):   # integer labels -> exact number ; label odd = q
    P=cache(len(labs),tuple(x%2 for x in labs)); return P.eval(tuple(Q(x-x%2,2) for x in labs))
def polyl(labs,pars):
    P=cache(len(labs),tuple(pars)).as_expr()
    return sp.expand(P.subs({T[i]:(sp.sympify(l)-p)/2 for i,(l,p) in enumerate(zip(labs,pars))},simultaneous=True))
minv=[]
def ray(p,x,start,step=2):
    """p(start+step*n)>0 for all n>=0 : direct values up to Cauchy bound"""
    P=sp.Poly(p,x)
    if P.degree()<=0: v=P.eval(0); minv.append(v); return v>0
    co=P.all_coeffs()
    if co[0]*(sp.sign(step))**P.degree()<=0: return False
    R=1+max(abs(z/co[0]) for z in co[1:]); n=0
    while True:
        z=start+step*n; v=P.eval(z)
        if v<=0: return False
        minv.append(v)
        if abs(z)>R and z*step>0: return True
        n+=1
def quad(p,g0,w0):
    """p(g,w)>0 for all g in g0+2N, w in w0+2N"""
    P=sp.Poly(p,g,w)
    for N in range(0,400,2):
        H=sp.Poly(P.as_expr().subs({g:g+g0+N,w:w+w0+N},simultaneous=True),g,w)
        if all(z>=0 for z in H.coeffs()) and H.eval((0,0))>0:
            for d in range(0,N,2):
                if not ray(P.eval(g,g0+d).as_expr() ,w,w0): return False
                if not ray(P.eval(w,w0+d).as_expr() ,g,g0): return False
            Nmax[0]=max(Nmax[0],N); return True
    return None
Nmax=[0]
def facet(F):  # fixed facet inside one cluster
    F=sorted(F); e=sp.sign(val(F)); bad=[]
    if e==0: return False,'D4=0'
    for l in range(F[0]-60,F[-1]+61):
        if l not in F and e*val(F+[l])<=0: bad.append(l)
    if bad: return False,bad
    for q in (0,1):
        p=e*polyl(F+[g],[x%2 for x in F]+[q])
        r=F[-1]+59; r+=(r-q)%2; l=F[0]-59; l-=(l-q)%2
        if not ray(p,g,r) or not ray(p,g,l,-2): return False,'ray'
    return True,None
if __name__=="__main__":
    print('c\'=',c1)
    sh=lambda f:tuple(sorted(x+1 for x in f))
    print('added:',[facet(sh(f))[0] for f in ADD(-9)])
    def cls(f): return min(tuple(sorted(y-(x-x%2) for y in f)) for x in f)
    rem={cls(sh(f)) for f in REM(-9)}; seen=set()
    G=14; res=[]
    for A in(0,1):
        for d in range(2,G):
            f=(A,A+1,A+d,A+d+1); ok=facet(f)[0]; r=cls(f) in rem
            if r: seen.add(cls(f))
            res.append(ok!=r)
    print('cyclic gaps 2..%d agree with list:'%(G-1),all(res),len(res),'removed classes seen',len(seen),len(rem))
    ok=[]
    for A in(0,1):
        ok.append(val([A,A+1])>0)
        for l in range(-60,60):
            if l not in(A,A+1): ok.append(val([A,A+1,l])>0)
        for q in(0,1):
            p=polyl([A,A+1,g],[A,1-A,q]); ok+= [ray(p,g,58+q),ray(p,g,-58+q,-2)]
    print('pair clusters',all(ok),len(ok))
    out=[]
    for A in(0,1):
        for d0 in(G,G+1):
            pj=(A+d0)%2; pr=[A,1-A,pj,1-pj]; F=[A,A+1,A+g,A+g+1]
            out.append(('D4',A,d0,ray(polyl(F,pr),g,d0)))
            for q in(0,1):
                r=2+((A+d0+2-q)%2)   # l=A+g+w right
                out.append(('right',A,d0,q,quad(polyl(F+[A+g+w],pr+[q]),d0,r)))
                r=1+((A-1-q)%2)      # l=A-w left
                out.append(('left',A,d0,q,quad(polyl(F+[A-w],pr+[q]),d0,r)))
                # middle l=A+w, 2<=w<=g-1 , total gap = w+v , v>=1, use g:=v ; region w>=2,v>=1,w+v>=d0
                w0=2+((A+2-q)%2); 
                v0=1+((d0-w0-1)%2)
                p=polyl([A,A+1,A+w+g,A+w+g+1,A+w],pr+[q])
                # diagonal corner w+v<G handled above by fixed facets: strips
                N=G+2; good=quad(p,v0+2*(N//2),w0+2*(N//2))
                P=sp.Poly(p,g,w); st=[]
                for i in range(N//2):
                    vv=v0+2*i; stw=max(w0,d0-vv); assert (stw-w0)%2==0; st.append(ray(P.eval(g,vv).as_expr(),w,stw))
                    ww=w0+2*i; stv=max(v0,d0-ww); assert (stv-v0)%2==0; st.append(ray(P.eval(w,ww).as_expr(),g,stv))
                out.append(('mid',A,d0,q,good and all(st)))
    print('gaps >=',G,all(x[-1] for x in out),len(out),[x for x in out if not x[-1]],'shift',Nmax)
    print('smallest value on rays',min(minv).evalf(5) if minv else None)
