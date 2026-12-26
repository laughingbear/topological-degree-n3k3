# a rule with many hubs: hubs dense along concave chain hugging images: random P,Q larger, pi = lines through (f,g) at points near walls
import random
from trace import *
rng=random.Random(99); best=0; mr=0; rat=0; H=defaultdict(int)
import time; t0=time.time(); N=0
while time.time()-t0<150:
    a=rng.randint(2,8); b=rng.randint(2,8); P,Q,_=rnd(rng,a,b,1,rng.choice([0,1,2]))
    # points: random curve near a line of random direction upward; take hull of images
    pts=[]
    s=Fr(rng.randint(-300,300),100)
    for k in range(60):
        y=Fr(rng.randint(-3000,3000),100); z=(s*y+Fr(rng.randint(-400,400),100),y); pts.append((amin(P,z)[0],amin(Q,z)[0]))
    pts.sort(); hull=[]
    for z in pts:
        while hull and hull[-1][1]<=z[1]: hull.pop()
        while len(hull)>1 and (hull[-1][0]-hull[-2][0])*(z[1]-hull[-2][1])-(hull[-1][1]-hull[-2][1])*(z[0]-hull[-2][0])>=0: hull.pop()
        hull.append(z)
    if len(hull)<3: continue
    X=[]
    for (u,w),(u2,w2) in zip(hull,hull[1:]): t=-(u2-u)/(w2-w); X.append((t,u+t*w))
    try: r=analyse(P,Q,X)
    except Degenerate: continue
    N+=1; H[r['best']]+=1; mr=max(mr,r['rmax'])
print('hull data',N,dict(sorted(H.items())),'max r',mr)
