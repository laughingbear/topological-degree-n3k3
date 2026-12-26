from my import *
from fam import ham,canon
import cmath
def rule(V,m):
    base=[(0,1,2,5),(0,1,2,-3),(0,1,-4,-2),(-1,0,2,4),(0,1,m,m+2),(-1,0,1,-m-1),(-1,0,1,-m)]
    new={tuple(sorted((x+r)%V for x in f)) for f in base for r in range(0,V,2)}
    new={f for f in new if len(set(f))==4}
    cyc={tuple(sorted({i,(i+1)%V,j,(j+1)%V})) for i in range(V) for j in range(V)}; cyc={f for f in cyc if len(f)==4}
    # boundary triangles (mod 2) of new part; choose removed part: facets with same boundary
    return new,cyc
def removed(V,m):
    """what is removed: derived below from V=36 and tested"""
    base=REM(m); return {tuple(sorted((x+r)%V for x in f)) for f in base for r in range(0,V,2)}
S=load('FAMILY-two-orbits.txt')
from fam import *
for hd,P in sorted(S,key=lambda x:len(x[1])):
    V=len(P);F=hull(P,range(V));c=ham(degs(F),V,V-5);G=set(canon(F,V,c))
    for m in range(3,V-3,2):
        new,cyc=rule(V,m)
        for s in (1,-1):
            T={tuple(sorted((s*x)%V for x in f)) for f in G}
            for r in range(V):
                U={tuple(sorted((x+r)%V for x in f)) for f in T}
                if U-cyc==new:
                    rem=cyc-U; o={min((tuple(sorted(((x+t+V//2)%V)-V//2 for x in f)) for t in range(0,V,2)),key=lambda z:(sum(abs(y) for y in z),z)) for f in rem}
                    print(V,'m',m,'removed',sorted(o)); break
    k=V//2; a=P[0];b=P[k]; 
    z=[complex(b[i]/b[0],b[i+1]/b[0])/complex(a[i]/a[0],a[i+1]/a[0]) for i in (1,3)]
    print('   ratio plane1 r %.6f steps %.4f ; plane2 r %.6f half-steps %.4f'%(abs(z[0]),cmath.phase(z[0])*k/2/math.pi,abs(z[1]),cmath.phase(z[1])*k/2/math.pi), 'step', [round(cmath.phase(complex(P[1][i],P[1][i+1])/complex(a[i],a[i+1]))*k/2/math.pi,3) for i in (1,3)])
