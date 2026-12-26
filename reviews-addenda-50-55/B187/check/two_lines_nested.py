# Review B187: Delaunay triangulation of points on two skew lines L1={(s,0,0)}, L2={(0,t,1)} plus hubs, with NESTED SCALES on L2.
# Exact (fractions). A sphere that meets L1 in s_i, s' and L2 in t_j, t' has power function
#   f(x,y,z) = x^2+y^2+z^2 - z - (s_i+s')x - (t_j+t')y + (1-z) s_i s' + z t_j t'.
# {h, s_i, t_j} is a strict face iff some s' strictly between the neighbours of s_i, t' strictly between the neighbours of t_j give
# f(h)=0 and f(h')>0 for all other hubs h'. For fixed h, i, j these are one linear equation and linear inequalities in (s',t').
import sys, math
from fractions import Fraction as F
from bisect import bisect_left
m=int(sys.argv[1]); N=2**m; L=m-3; Lam=256; th=F(3,4)
cols=[F(i,N) for i in range(N+1)]
rows=[]; hubs=[]
for l in range(L):
    T0=F(Lam)**(L-l); w=th/2**(l+1); M=int(w*N)
    for a in range(2**l):
        c=F(2*a+1,2**(l+1)); z=w*w/(1+c*c+T0*T0); hubs.append((l,c,w,((1-z)*c,z*T0,z)))
    Tax=math.sqrt(float(1+T0*T0))
    for k in range(1,2*M-1):        # two rows per column step; heights of the upper arc
        u=(k+0.5)/(2*M); rows.append((T0+F(Tax*math.sqrt(1-u*u)).limit_denominator(10**9),l))
rows+= [(F(-Lam),-1),(F(Lam)**(L+2),-1)]
rows=sorted(set(rows)); tv=[t for t,_ in rows]; assert len(set(tv))==len(tv)
n=len(cols)+len(rows)+len(hubs)
def face(hi,i,j):
    """exact: is {hub, cols[i], rows[j]} a strict face"""
    x,y,z=hubs[hi][3]; s,t=cols[i],tv[j]
    A=(1-z)*s-x; B=z*t-y; C=x*x+y*y+z*z-z-s*x-t*y      # f(h)=C + A s' + B t'
    if A==0 or B==0: return False
    lo,hi=cols[i-1],cols[i+1]                          # s' range
    e1,e2=sorted(((-C-B*tv[j-1])/A,(-C-B*tv[j+1])/A)); lo=max(lo,e1); hi=min(hi,e2)
    if lo>=hi: return False
    for q,(l2,c2,w2,(X,Y,Z)) in enumerate(hubs):
        if q==hi_skip[0]: continue
        A2=(1-Z)*s-X; B2=Z*t-Y; C2=X*X+Y*Y+Z*Z-Z-s*X-t*Y
        k=A2-B2*A/B; c0=C2-B2*C/B                      # f(h') = c0 + k s'
        if k>0: lo=max(lo,-c0/k)
        elif k<0: hi=min(hi,-c0/k)
        elif c0<=0: return False
        if lo>=hi: return False
    return True
hi_skip=[None]; fam=[]; per={}
for q,(l,c,w,h) in enumerate(hubs):
    hi_skip[0]=q; ci=int(c*N); M=int(w*N); T0=F(Lam)**(L-l)
    rr=[j for j,(t,ll) in enumerate(rows) if ll==l]; Tax=math.sqrt(float(1+c*c+T0*T0)); used=set(); usedr=set(); cnt=0
    for idx,j in enumerate(rr):
        side=1 if idx%2 else -1
        v=float((tv[j]-T0))/Tax; off=math.sqrt(max(0.0,1-v*v))*M
        for sd in (side,-side):
            done=False
            for d in (0,1,-1):
                i=ci+sd*(int(off)+d)
                if 1<=i<N and i not in used and face(q,i,j):
                    used.add(i); fam.append((q,i,j)); cnt+=1; done=True; break
            if done: break
    per[l]=per.get(l,0)+cnt
ok=all(len({(a[u],a[v]) for a in fam})==len(fam) for u,v in ((0,1),(0,2),(1,2)))
print(f"N={N} points n={n} (columns {len(cols)}, rows {len(rows)}, hubs {len(hubs)}) members {len(fam)} edge-disjoint {ok} members/n {len(fam)/n:.3f} members/(n log2 n) {len(fam)/n/math.log2(n):.4f} per level {per}")
