"""Gamma_k = screw(4k; k, k+1) confirmation. Exact integer arithmetic (core89). Generating rule:
p_j = round(M*(cos 2pi k j/V, sin 2pi k j/V, cos 2pi (k+1) j/V, sin 2pi (k+1) j/V)) + noise_j, j = 1..V,
noise_j = 4 independent uniform integers in [-eps, eps] drawn from random.Random(seed) in order j=1..V, coordinate 1..4."""
import sys,math,random,itertools,json,time; sys.path.insert(0,'/home/claude/review89/rev')
from core89 import *
def screw(V,a,b,M,eps,seed):
    r=random.Random(seed)
    return [tuple(int(round(M*c))+r.randint(-eps,eps) for c in (math.cos(2*math.pi*a*j/V),math.sin(2*math.pi*a*j/V),math.cos(2*math.pi*b*j/V),math.sin(2*math.pi*b*j/V))) for j in range(1,V+1)]
def nzero_minors(G):
    return sum(1 for c in itertools.combinations(range(len(G)),4) if det4(*[G[i] for i in c])==0)
def inv(G,seeds=(1,2)):
    S=twist(G)
    xs=[lk(G,anti(G),seed=s) for s in seeds]          # two different cone points
    H,Q=halves(S)
    x2s=[lk(S,anti(H),seed=s)+lk(S,anti(Q),seed=s) for s in seeds]
    assert len(set(xs))==1 and len(set(x2s))==1, (xs,x2s)
    return xs[0],x2s[0]
out={}
mode=sys.argv[1]
if mode=='family':
    for k in range(3,11):
        V=4*k; rows=[]
        for (M,eps,seed) in ((10**6,40,11),(10**6,40,22),(10**6,40,33),(10**9,10**4,44),(10**6,2000,55)):
            G=screw(V,k,k+1,M,eps,seed)
            z=nzero_minors(G); x,x2s=inv(G)
            rows.append(dict(M=M,eps=eps,seed=seed,zero_minors=z,x=x,x2s=x2s))
            print(k,V,M,eps,seed,'zero minors',z,'x',x,'x2*',x2s,'pred',k*(k+1),2*k*(k-1),flush=True)
            if k==10 and seed==11: json.dump(G,open('gamma10_seed11.json','w'))
        # unperturbed degeneracy count
        G0=screw(V,k,k+1,10**6,0,0)
        print(k,'unperturbed zero minors',nzero_minors(G0),flush=True)
if mode=='cable':
    G=[tuple(v) for v in json.load(open('gamma10_seed11.json'))]
    r=random.Random(77); m=2
    C=[tuple(10**4*c+r.randint(-10**8,10**8) for c in G[j]) for kk in range(m) for j in range(len(G))]
    t=time.time(); z=nzero_minors(C); print('cable V',len(C),'zero minors',z,'(%.0fs)'%(time.time()-t),flush=True)
    print('cable x, x2*',inv(C),flush=True)
