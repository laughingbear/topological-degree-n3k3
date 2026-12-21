import sys; sys.path.insert(0,'/home/claude/review90/rev'); sys.path.insert(0,'/home/claude/review90/prev/rev89')
import numpy as np, random, lkw, core89
# det sanity + agreement with exact core89 on random integer polygons
rng=np.random.default_rng(1); bad=0
for t in range(150):
    V=int(rng.integers(5,13)); G=[tuple(int(v) for v in rng.integers(-3000,3000,4)) for _ in range(V)]
    P=lkw.Poly(np.array(G,float)/3000.,[(4*j+1,0) for j in range(V)],10**9)
    try: a=lkw.x(P)
    except lkw.Deg: continue
    b=core89.x_(G)
    if V%2==0:
        a2=lkw.x2(P); b2=core89.x2_(G)
    else: a2=b2=0
    if (a,a2)!=(b,b2): bad+=1; print('MISMATCH',V,a,b,a2,b2)
print('random int polygons: mismatches',bad)
# hopf calibration
h1=lkw.Poly([(1,0,0,0),(0,1,0,0),(-1,0,0,0),(0,-1,0,0)],[(1,0),(5,0),(9,0),(13,0)],10**9)
h2=lkw.Poly([(0,0,1,0),(0,0,0,1),(0,0,-1,0),(0,0,0,-1)],[(17,0),(21,0),(25,0),(29,0)],10**9)
print('hopf',lkw.lk(h1,h2))
