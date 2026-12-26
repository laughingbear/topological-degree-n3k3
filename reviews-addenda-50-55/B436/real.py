import sys,math,random,cmath
from R import *
from mpmath import mp,mpf,pi,cos,sin,exp
mp.prec=400
def pts(k,par,B=260):
    s,a,b,c=map(mpf,par); th=2*pi/k; P=[None]*(2*k)
    for j in range(k):
        v=[mpf(1),cos(j*th),sin(j*th),cos(2*j*th),sin(2*j*th)]; w=[mpf(1)]
        for q in (1,2):
            x=q*th; r=exp(-a*x**2+c*x**4); ph=s*x-b*x**3+j*x; w+=[r*cos(ph),r*sin(ph)]
        for o,u in((0,v),(1,w)): P[2*j+o]=tuple(int(mp.nint(z*mpf(2)**B)) for z in u)
    return P
def test(k,par):
    P=pts(k,par);V=2*k
    try:F=hull(P,range(V))
    except Bad as e:return None
    certify(P,range(V),F)
    Fs=set(F); d=degs(F); 
    h=defaultdict(int)
    for x in d.values():h[x]+=1
    hit=[]
    for m in range(7,V-8,2):
        try: S=sph(V,m)
        except AssertionError: continue
        for s in(1,-1):
            for o in(0,1):
                if {tuple(sorted((s*x+o)%V for x in f)) for f in S}==Fs: hit.append((m,s,o))
    return len(d)==V*(V-1)//2,beta(F)/V,dict(sorted(h.items())),hit
if __name__=='__main__':
    # q placed after or before p by quarter-ish step
    for par in [(-.24825,.0740,.002,-.0216),(.24825,.0740,-.002,-.0216)]:
        for k in (18,20,24,30): print(k,par,test(k,par))
