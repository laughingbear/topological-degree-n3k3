from real import *
from srch import facets
x=(0.2494,0.0756,-0.0135,-0.0319)
for k in (100,125,150,200,300,500):
    V=2*k;P=pts(k,x);bad=0;n=0
    for f in facets(V-9,0,V):
        f=[(y+1)%V for y in f]; N=cross(*(P[i] for i in f)); v=[dot(N,P[l]) for l in range(V) if l not in f]; n+=1
        if not(all(z>0 for z in v) or all(z<0 for z in v)): bad+=1
    print('fixed par V',V,'facet orbits',n,'bad',bad,flush=True)
