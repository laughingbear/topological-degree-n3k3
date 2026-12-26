# climb: keep a good (z, family); kick, or change the family a little, solve again. FLOAT search, exact count at the end.
# usage: np nq nx seconds seed [pattern name or -]
import numpy as np,time,sys,collections,os
from slp import *; from exact import *
from pat import P
def ok(z,N,fam,tol=1e-6):
    pat=np.array(fam,np.int64)
    return viol(*N,pat,z,0.)<tol*1.0
def count(z,N,pat):
    p,q,X=fromfloat(*N,z); return [m for m in range(len(pat)) if member(p,q,X,*pat[m]) is not None]
def kick(z,N,M,rng,bad):
    z=z.copy();n1,n2,n3=N;o=3*(n1+n2)+2*n3;r=rng.random()
    if r<.35:
        a=rng.integers(n1+n2); z[3*a:3*a+3]=rng.normal(size=3)*.6
    elif r<.55:
        z[:o]+=rng.normal(size=o)*10**rng.uniform(-2.5,-.5)
    elif r<.7:
        a=rng.integers(n3);z[3*(n1+n2)+a]=rng.uniform(.05,.95);z[3*(n1+n2)+n3+a]+=rng.normal()*.2
    if len(bad) and r<.9:
        for m in bad: z[o+2*m:o+2*m+2]=rng.uniform(-1.5,1.5,2)
    elif r>=.7: z[o:]+=rng.normal(size=2*M)*10**rng.uniform(-2,0)
    return z
def main():
    N=tuple(int(a) for a in sys.argv[1:4]);T=float(sys.argv[4]);seed=int(sys.argv[5]);rng=np.random.default_rng(seed)
    name=sys.argv[6] if len(sys.argv)>6 else '-'
    t0=time.time();top=0;runs=0;hist=collections.Counter()
    while time.time()-t0<T:
        runs+=1
        if name!='-':
            pr=[rng.permutation(k) for k in N]; pat=[(pr[0][i],pr[1][j],pr[2][x]) for i,j,x in P[name]]
        else:   # random Latin rectangle by greedy choice
            pat=[]
            for i in rng.permutation(N[0]):
                for j in rng.permutation(N[1]):
                    ux={x for a,b,x in pat if a==i or b==j}; f=[x for x in range(N[2]) if x not in ux]
                    if f: pat.append((i,j,rng.choice(f)))
        best_z=None;bk=-1
        for s in range(6):
            z,w=solve(*N,pat,rng,delta=.004,iters=40); k=len(count(z,N,pat))
            if k>bk: bk=k;best_z=z
        stall=0;z=best_z;good=count(z,N,pat);M=len(pat)
        while stall<60 and time.time()-t0<T and bk<M:
            bad=[m for m in range(M) if m not in good]
            pat2=list(pat)
            if name=='-' and rng.random()<.5:   # change hubs of the bad ones / swap in allowed triples
                keep=[pat[m] for m in good]
                if rng.random()<.4 and keep: keep.pop(rng.integers(len(keep)))
                cand=[(i,j,x) for i in range(N[0]) for j in range(N[1]) for x in range(N[2])]; rng.shuffle(cand)
                for c in cand:
                    c=tuple(int(u) for u in c)
                    if all(sum(a==b for a,b in zip(c,d))<2 for d in keep): keep.append(c)
                o=3*(N[0]+N[1])+2*N[2]; old={tuple(int(u) for u in pat[m]):z[o+2*m:o+2*m+2] for m in range(M)}
                pat2=[tuple(int(u) for u in c) for c in keep]; v=np.array([old.get(c,rng.uniform(-1.5,1.5,2)) for c in pat2])
                z1=np.concatenate([z[:o],v.ravel()]); bad2=[]
            else: z1=z;bad2=bad
            M2=len(pat2)
            z1=kick(z1,N,M2,rng,bad2)
            z2,w=solve(*N,pat2,rng,z=z1,delta=10**rng.uniform(-3.3,-2),iters=25,tr=.2,eps=10**rng.uniform(-2.5,-1.3))
            g=count(z2,N,pat2);k=len(g)
            if k>=bk:
                if k>bk: stall=0
                else: stall+=1
                z=z2;pat=pat2;good=g;bk=k;M=M2
            else: stall+=1
        hist[bk]+=1
        if bk>top:
            top=bk;fam=[pat[m] for m in good];p,q,X=fromfloat(*N,z)
            b=best(allmembers(p,q,X)); top=max(top,len(b))
            print(N,name,'best',top,'run',runs,round(time.time()-t0),flush=True)
            import json; fn='cert_%d_%d_%d_%d.json'%(*N,top)
            json.dump({'p':[[str(u) for u in r] for r in p],'q':[[str(u) for u in r] for r in q],'hubs (s,t,h)':[[str(u) for u in r] for r in X],
              'family':[[int(u) for u in m] for m in b],'points':[[str(u) for u in member(p,q,X,*m)] for m in b]},open(fn,'w'))
            if top==min(N[0]*N[1],N[0]*N[2],N[1]*N[2]): break
    print(N,name,'runs',runs,sorted(hist.items()),flush=True)
main()
