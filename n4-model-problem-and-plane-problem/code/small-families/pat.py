# how often is a given pattern reached completely? usage: name seconds seed
import numpy as np,time,sys,collections
from slp import *; from exact import *
def cyc(*L):   # two hubs: x0 has (i,i), x1 has (i,next i) in cycles of lengths L
    out=[];o=0
    for l in L:
        for i in range(l): out+=[(o+i,o+i,0),(o+i,o+(i+1)%l,1)]
        o+=l
    return out
P={'Z3':[(i,j,(i+j)%3) for i in range(3) for j in range(3)],
 'Z3-1':[(i,j,(i+j)%3) for i in range(3) for j in range(3)][1:],
 'Z4':[(i,j,(i+j)%4) for i in range(4) for j in range(4)],
 'V4':[(i,j,i^j) for i in range(4) for j in range(4)],
 'c3':cyc(3),'c4':cyc(4),'c22':cyc(2,2),'c5':cyc(5),'c32':cyc(3,2),'c222':cyc(2,2,2),'c33':cyc(3,3),
 'h3c4':[(i,(i+x)%4,x) for i in range(4) for x in range(3)],
 'h3v4':[(i,i^x,x) for i in range(4) for x in range(3)],
 'p3Z4':[(i,(i+x)%4,x) for i in range(3) for x in range(4)],
 'p3V4':[(i,i^x,x) for i in range(3) for x in range(4)],
 'p2Z3':[(i,(i+x)%3,x) for i in range(2) for x in range(3)],
 'p2Z4':[(i,(i+x)%4,x) for i in range(2) for x in range(4)],
 'p2V4':[(i,i^x,x) for i in range(2) for x in range(4)],
 'h3c5':[(i,(i+x)%5,x) for i in range(5) for x in range(3)],
}
if __name__=='__main__':
    name=sys.argv[1];T=float(sys.argv[2]);rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
    pat0=P[name];N=[max(a[k] for a in pat0)+1 for k in range(3)]
    H=collections.Counter();t0=time.time();full=collections.Counter();c=0
    while time.time()-t0<T:
        pr=rng.permutation(N[2]);pat=[(i,j,pr[x]) for i,j,x in pat0];c+=1
        z,w=solve(*N,pat,rng); p,q,X=fromfloat(*N,z)
        k=sum(member(p,q,X,*a) is not None for a in pat);H[k]+=1
        if k==len(pat):
            if not full: np.save(f'full_{name}.npy',np.concatenate([pr,z])); print(name,'found at start',c,round(time.time()-t0,1),flush=True)
            full[tuple(int(u) for u in pr)]+=1
    print(name,'of',len(pat0),'starts',c,sorted(H.items())[-5:],dict(full),flush=True)
