from planar import chained, jvec
from cyc import cyc_edge_vec
import itertools,sys
V=int(sys.argv[1]); N=V-2
cache={}
def vec(h,s):
    k=(h,tuple(s))
    if k not in cache: cache[k]=jvec(chained(h,list(s)))
    return cache[k]
for g in range(2,V//2):
    dc=cyc_edge_vec(V,0,g+1)
    found=[]
    # 3-gon with chains (a,b,0) a+b=N-3 ; 5-gon chains positions
    A3=[(3,(a,N-3-a,0)) for a in range(0,N-2)]
    A5=[]
    for a in range(0,N-4):
        for pos in [(a,0,N-5-a,0,0),(a,N-5-a,0,0,0)]:
            A5.append((5,pos))
    for t3 in A3:
        v3=vec(*t3)
        for t5 in A5:
            v5=vec(*t5)
            if all(x+y==2*z for x,y,z in zip(v3,v5,dc)):
                found.append((t3,t5))
    print("gap",g,dc[:6],"pairs:",found[:4])
