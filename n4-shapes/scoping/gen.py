import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# random configurations climbed to a target depth (>= 3); objective (depth, fewer minimal half-space sets); small moves
import sys, random, itertools, time, json
from hs import *
def ok(C,V): return all(det4([C[q] for q in S])!=0 for S in itertools.combinations(range(V),4))
def score(C,b):
    H=halfspace_sets(C,b+1); d=min(len(U) for U in H)
    return d*10000-sum(len(U)==d for U in H), d
def climb(V, target, rng, T=60, R=1000):
    b=(V-3)//2
    while True:
        C=[[rng.randint(-R,R) for _ in range(4)] for _ in range(V)]
        if ok(C,V): break
    sc,d=score(C,b); t0=time.time()
    while d<target and time.time()-t0<T:
        C2=[list(r) for r in C]; k=rng.randrange(V)
        C2[k]=[c+rng.randint(-R//4,R//4) for c in C2[k]] if rng.random()<0.8 else [rng.randint(-R,R) for _ in range(4)]
        if not ok(C2,V): continue
        s2,d2=score(C2,b)
        if s2>=sc: C,sc,d=C2,s2,d2
    return C,d
if __name__=='__main__':
    V=int(sys.argv[1]); target=int(sys.argv[2]); n=int(sys.argv[3]); seed=int(sys.argv[4]); T=float(sys.argv[5])
    rng=random.Random(seed); out=[]
    for i in range(n):
        C,d=climb(V,target,rng,T)
        print(f'V={V} config {i}: depth {d}', flush=True)
        if d>=target: out.append(C)
    json.dump(out, open(f'confs_{V}_{target}_{seed}.json','w'))
