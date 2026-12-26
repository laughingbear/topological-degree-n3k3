# Average degree of random smaller shapes inside the alternating cyclic map. Surface of a cyclic shape with corners in cyclic order 0..s-1:
# tetrahedra {i,i+1,j,j+1}. Vectors (-1)^i (1,t,t^2,t^3), t = i (whole numbers). Degree at a direction u, exact integers.
import random
from itertools import combinations
def d3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def d4(m): return sum((-1)**k*m[0][k]*d3(*[[r[j] for j in range(4) if j!=k] for r in m[1:]]) for k in range(4))
sg=lambda x:(x>0)-(x<0)
def degree(R,C,u):
    s=len(R); d=0
    for i in range(s):
        for j in range(i+2,s):
            if (j+1)%s==i: continue
            t=[i,i+1,j,(j+1)%s]; 
            o=1
            if t[3]==0: t=[0,i,i+1,j]; o=1 # sorted order; Gale evenness: orientation of a facet in sorted order is the same up to the sign below
            if len(set(t))<4: continue
            # orientation = sign of (sorted facet, any other corner) for the moment curve: (-1)^(number of facet corners after it)
            e=next(k for k in range(s) if k not in t); o=(-1)**sum(k>e for k in t)
            M=[C[R[k]] for k in t]; D=sg(d4(M))
            if all(sg(d4([u if a==b else M[a] for a in range(4)]))==D for b in range(4)): d+=o*D
    return d
random.seed(3)
for V in (12,16,24,32,48):
    C=[[(-1)**i*x for x in (1,2*i-V+1,(2*i-V+1)**2,(2*i-V+1)**3)] for i in range(V)]
    out=[]
    for f in (1,.95,.9,.8,.7,.5,.3):
        s=round(f*V); 
        if s<6: continue
        n=1 if s==V else 40; ds=[]
        for _ in range(n):
            R=sorted(random.sample(range(V),s)); u=[random.randint(-10**3,10**3)*w for w in (V**3,V*V,V,1)][::-1]; ds.append(degree(R,C,u))
        out.append(f"{s}:{sum(ds)/n/s/s:+.4f}")
    print(V,' '.join(out),flush=True)
