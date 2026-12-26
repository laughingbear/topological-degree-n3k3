import mpmath as mp, math
from itertools import combinations
from comb import S,check
from real import opt,exact,setup
mp.mp.dps=80
def P_(V,p,D=10**60):
    k=V//2;h=2*mp.pi/k;s,a,b,c=[mp.mpf(x) for x in p];P=[]
    for l in range(V):
        j,o=divmod(l,2);r_=[D]
        for r in(1,2):
            x=r*h;z=mp.expj(r*j*h)*(mp.exp(-a*x*x+c*x**4)*mp.expj(s*x-b*x**3) if o else 1)
            r_+=[int(mp.nint(z.real*D)),int(mp.nint(z.imag*D))]
        P.append(r_)
    return P
def d3(M): return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
def d4(M): return sum((-1)**c*M[0][c]*d3([[r[x] for x in range(4) if x!=c] for r in M[1:]]) for c in range(4))
def test(V,p):
    P=P_(V,p); reps={min(tuple(sorted((y+1-(x+1-(x+1)%2))%V for y in f)) for x in f) for f in S(V,V-9)}
    bad=0;mn=None
    for f in reps:
        M=[P[i] for i in f];n=[(-1)**c*d4([[r[x] for x in range(5) if x!=c] for r in M]) for c in range(5)]
        v=[sum(x*y for x,y in zip(n,P[l]))>0 for l in range(V) if l not in f]
        if len(set(v))>1: bad+=1
    return len(reps),bad
p=('.2494','.0756','-.0135','-.0319')
for V in(100,200,300,400,600): print(V,test(V,p),flush=True)
for sd in(2,3,4):
    L,q,b=opt(50,41,(0.267,0.0762,-0.01355,-0.0351),it=3000,seed=sd)
    if b>0: print(50,b,exact(50,L,q)); break
# leading term: det / (C h^10 prod_{between}S * prod Delta)
import sympy as sp, lim
def ratio(V,cl):   # cl: list of clusters (label tuples)
    P=P_(V,p);k=V//2;h=2*mp.pi/k; lab=[x for c in cl for x in c]
    D=mp.mpf(1)
    M=mp.matrix([[mp.mpf(z)/10**60 for z in P[l%V]] for l in lab]); dt=mp.det(M)
    pr=mp.mpf(1)
    for c in cl: v=lim.val(list(c)); pr*=mp.mpf(v.p)/v.q
    for i,j in combinations(range(len(cl)),2):
        for x in cl[i]:
            for y in cl[j]: pr*=2/h*mp.sin(h*((y-y%2)-(x-x%2))/4)
    return dt/(pr*h**10)
import sys; sys.argv=['x','B']; lim.c1=sp.Rational(-319,10000)+lim.a**2/2
for V in(400,1600,6400,102400):
    # only needed points
    k=V//2
    class LP(dict): pass
    def P1(V,p_,D=10**60):
        class A:
            def __getitem__(s,l):
                h=2*mp.pi/(V//2);j,o=divmod(l,2);r_=[D];S_,a,b,c=[mp.mpf(x) for x in p_]
                for r in(1,2):
                    x=r*h;z=mp.expj(r*j*h)*(mp.exp(-a*x*x+c*x**4)*mp.expj(S_*x-b*x**3) if o else 1)
                    r_+=[int(mp.nint(z.real*D)),int(mp.nint(z.imag*D))]
                return r_
        return A()
    P_=P1
    T=2*int(V**.5/2); far=2*(V//5)
    print(V,[mp.nstr(ratio(V,c),8) for c in ([(0,1,3,7,2)],[(0,1,2),(far,far+1)],[(0,1,3),(T,T+1)],[(0,1),(T,),(far,far+1)],[(1,2),(T+1,T+2),(2*T,)],[(0,),(T,),(3*T,),(far+1,),(2*far,)])],flush=True)
