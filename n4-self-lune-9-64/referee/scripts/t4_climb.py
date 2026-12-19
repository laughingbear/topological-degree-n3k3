# adversarial hill-climbing on slacks. usage: t4_climb.py OBJ V steps seed start(rand|rec)
import random, math, sys
from core import *; from selfq import *
OBJ, V, STEPS, SEED, START = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rng=random.Random(SEED)
S=10**6
def rec(V):
    p,q=(V-1)//2,(V-3)//2
    return [tuple(int(round(S*f))+rng.randint(-50,50) for f in (math.cos(p*t),math.sin(p*t),math.cos(q*t),math.sin(q*t))) for t in [2*math.pi*k/V for k in range(V)]]
def val(P, reps=2):
    best=None
    for _ in range(reps):
        R=analyse(P,rng,do_types=False)
        x,y,z,wt,a,b=R['x'],R['y'],R['z'],R['wt'],R['a'],R['b']; N0=V*(V-3)//2
        if x<0: x,y,z,wt=-x,-y,-z,-wt
        v={'III': abs(x)+abs(y)+2*abs(z)+abs(wt)/2-N0,
           'II': abs(2*z-wt)-2*b,
           'Ia': abs(2*x-2*y)-a, 'Ib': abs(2*x-z)-a,
           'ThB': x-V*V/4-wt/4,
           'Z': z-b, 'absZ': abs(z)-b,
           'x': x}[OBJ]
        best=v if best is None else max(best,v)
    return best, (x,y,z,wt,a,b)
P = rec(V) if START=='rec' else [rand_vec(rng,S) for _ in range(V)]
while True:
    try: cur,info=val(P); break
    except Degenerate: P=[rand_vec(rng,S) for _ in range(V)]
best=cur; bestinfo=info
for step in range(STEPS):
    Q=list(P); k=rng.randrange(V)
    sc=rng.choice([S//1000,S//100,S//10,S])
    Q[k]=tuple(x+rng.randint(-sc,sc) for x in Q[k])
    if rng.random()<0.2:
        k2=rng.randrange(V); Q[k2]=tuple(x+rng.randint(-sc,sc) for x in Q[k2])
    try: v,info=val(Q)
    except Degenerate: continue
    if v>=cur:
        P,cur=Q,v
        if v>best: best,bestinfo=v,info
print(f"OBJ={OBJ} V={V} start={START} seed={SEED} best={best} (x,y,z,wt,a,b)={bestinfo}")
