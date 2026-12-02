import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# E2: deep configurations from the extremal trig map (depth b), perturbed, then climbed toward depth b+1;
# for each: adversarial labeling minimising the coverage margin (hand-proved bounds only).
import sys, random, itertools, time, json
from cover import *
V=int(sys.argv[1]); seed=int(sys.argv[2]); T=float(sys.argv[3]) if len(sys.argv)>3 else 60
b=(V-3)//2; D=(V-1)*(V-3)//8; rng=random.Random(seed)
def ok(C): return all(det4([C[q] for q in S])!=0 for S in itertools.combinations(range(V),4))
def score(C):
    chi=chis(C); H=halfspace_sets(C,b+1,chi); d=min(len(U) for U in H)
    return d*10000-sum(len(U)==d for U in H), H, d
C=trigmap(V); C=[[c//1000+rng.randint(-20,20) for c in row] for row in C]
while not ok(C): C=[[c+rng.randint(-2,2) for c in row] for row in C]
sc,H,d=score(C); t0=time.time()
while time.time()-t0<T and d<b+1:
    C2=[list(r) for r in C]; k=rng.randrange(V); C2[k]=[c+rng.randint(-300,300) for c in C2[k]]
    if not ok(C2): continue
    s2,H2,d2=score(C2)
    if s2>=sc: C,sc,H,d=C2,s2,H2,d2
H=[tuple(sorted(U)) for U in H]
def margin(perm):
    best=None
    for U in H:
        L=frozenset(perm[k] for k in U); bd,src=bound(L,V)
        if best is None or bd<best[0]: best=(bd,src,canon(L,V))
    return D-best[0], best
ms=[margin(rng.sample(range(V),V))[0] for _ in range(100)]
best_adv=None
for restart in range(4):
    perm=list(range(V)); rng.shuffle(perm); mg,bs=margin(perm)
    for it in range(1500):
        i,j=rng.sample(range(V),2); p2=perm[:]; p2[i],p2[j]=p2[j],p2[i]; m2,b2=margin(p2)
        if m2<=mg: perm,mg,bs=p2,m2,b2
    if best_adv is None or mg<best_adv[0]: best_adv=(mg,bs,perm)
mg,bs,perm=best_adv
Cl=[None]*V
for k in range(V): Cl[perm[k]]=C[k]
dg=Map(Cl).deg(rng)
# shapes of the minimal half-space sets under the adversarial labeling
mins=sorted({canon(frozenset(perm[k] for k in U),V) for U in H if len(U)==d})
print(f'V={V} seed={seed}: depth {d} (b={b}), #sets of min size {sum(len(U)==d for U in H)}; random labelings: min margin {min(ms)}, uncovered {sum(m<0 for m in ms)}/100; '
      f'ADVERSARIAL: margin {mg}, best proved set {bs}; deg {dg} (D={D}); min-size shapes: {len(mins)}', flush=True)
json.dump({'V':V,'seed':seed,'C_labeled':Cl,'margin':mg,'deg':dg,'depth':d,'best':str(bs),'minshapes':mins}, open(f'adv2_{V}_{seed}.json','w'))
