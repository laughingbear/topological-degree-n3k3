# usage: np nq nx seconds seed pattern(name|rand|own) ; pattern search with lm.py, exact count at the end
import numpy as np,time,sys,collections,json
from lmhalf import *; from exact import *; from pat import P
def randpat(N,rng):
    pat=[]
    for i in rng.permutation(N[0]):
        for j in rng.permutation(N[1]):
            ux={x for a,b,x in pat if a==i or b==j}; f=[x for x in range(N[2]) if x not in ux]
            if f: pat.append((i,j,rng.choice(f)))
    return pat
def save(N,z,b,p,q,X,tag=''):
    fn='half_%d_%d_%d_%d%s.json'%(*N,len(b),tag)
    json.dump({'p':[[str(u) for u in r] for r in p],'q':[[str(u) for u in r] for r in q],'hubs (s,t,h)':[[str(u) for u in r] for r in X],
     'family':[[int(u) for u in m] for m in b],'points':[[str(u) for u in member(p,q,X,*m)] for m in b]},open(fn,'w'))
if __name__=='__main__':
    N=tuple(int(a) for a in sys.argv[1:4]);T=float(sys.argv[4]);sd=int(sys.argv[5]);rng=np.random.default_rng(sd);seed(sd);name=sys.argv[6]
    hops=int(sys.argv[7]) if len(sys.argv)>7 else 60
    t0=time.time();H=collections.Counter();top=0;c=0;full=0
    while time.time()-t0<T:
        c+=1
        if name=='rand': pat=randpat(N,rng)
        elif name=='own': pat=[(i,j,i*N[1]+j) for i in range(N[0]) for j in range(N[1])]
        else:
            pr=[rng.permutation(k) for k in N]; pat=[(pr[0][i],pr[1][j],pr[2][x]) for i,j,x in P[name]]
        pat=np.array(pat,np.int64)
        z,w,cc,k=hop(*N,pat,rstart(*N,len(pat)),.05,10**rng.uniform(-3.5,-1),hops,60)
        if name=='rand' or k==len(pat) or k>top:
            p,q,X=fromfloat(*N,z,10**7); 
            if name=='rand': b=best(allmembers(p,q,X))
            else: b=[tuple(int(u) for u in a) for a in pat if member(p,q,X,*a) is not None]
            k=len(b)
            if k>top:
                top=k;save(N,z,b,p,q,X,'' if name=='rand' else '_'+name);print(N,name,'best',k,'of',len(pat),'start',c,round(time.time()-t0),flush=True)
            if k==len(pat): 
                full+=1
                if name!='rand' and len(sys.argv)<=8: break
        H[int(k)]+=1
    print(N,name,'starts',c,'full',full,sorted(H.items())[-6:],round(time.time()-t0),flush=True)
