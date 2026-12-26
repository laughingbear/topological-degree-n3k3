import numpy as np, bisect, math
rng=np.random.default_rng(3); res={}; bad=0; sb=0; tot=0
for trial in range(300):
    n=int(rng.integers(60,200)); 
    # additive data with slowly varying gaps + jitter
    j=rng.uniform(.05,3.0)
    a=np.sort(np.arange(n)+rng.uniform(-j,j,n)); b=np.sort(np.arange(n)+rng.uniform(-j,j,n)); 
    d=np.sort(np.arange(2*n)+rng.uniform(-j,j,2*n))
    M={}
    ux=set()
    for i in range(n):
        for k in range(n):
            if rng.random()<rng.choice([.5,.9]):
                x=i+k-int(rng.integers(2,3))
                if 0<=x<2*n and a[i]+b[k]-d[x]>0: M[(i,k,x)]=a[i]+b[k]-d[x]
    G=[a,b,d]
    def cnt(arr,lo,hi): return max(0,bisect.bisect_left(arr,hi)-bisect.bisect_right(arr,lo))
    L=0
    for (i,k,x),s in M.items():
        L=max(L,cnt(a,a[i]-s,a[i]),cnt(b,b[k]-s,b[k]),cnt(d,d[x],d[x]+s))
    T=int(rng.integers(20,60))
    for mv in range(3):
        for fx in range(3):
            if fx==mv: continue
            v=3-mv-fx; g={}
            for m,s in M.items(): g.setdefault((m[fx],m[mv]//T),[]).append((m[mv],m[v],s))
            for key,l in g.items():
                l.sort(); I=l; lenI=G[mv][l[-1][0]]-G[mv][l[0][0]]; N=len(l)
                for h,(u,vv,s) in enumerate(l):
                    lo=h; hi=N-1-h; need=min(lo,hi)-2*L-5
                    if need<1: continue
                    tot+=1; val=G[v][vv]
                    bl=sum(1 for e in l if 0<val-G[v][e[1]]<=lenI+1e-9); ab=sum(1 for e in l if 0<G[v][e[1]]-val<=lenI+1e-9)
                    if min(bl,ab)<need: bad+=1
                    if s>lenI+1e-9: sb+=1
                    res[(mv,fx)]=res.get((mv,fx),0)+1
print("transfer tests",tot,"bad",bad,"s bad",sb,res)
# block step
nb=0;f=0;maxp=0
for trial in range(300):
    n=150; sc=rng.uniform(.5,3)
    a,b,d=[np.sort(rng.normal(size=n)*sc if rng.random()<.5 else rng.random(n)**3*sc) for _ in range(3)]
    for _ in range(300):
        i,k,x=rng.integers(0,n,3); s=a[i]+b[k]-d[x]
        if s<=0: continue
        Dp=((a>a[i]-s)&(a<a[i])).sum();Dq=((b>b[k]-s)&(b<b[k])).sum();Dx=((d>d[x])&(d<d[x]+s)).sum()
        mx=max(Dp,Dq,Dx)
        if mx<8: continue
        K=8*2**int(math.log2(mx/8)); kk=K//2
        if mx==Dq: a_,b_,i_,k_=b,a,k,i
        else: a_,b_,i_,k_=a,b,i,k
        if mx==Dx:
            B=d[x//kk*kk:(x//kk+1)*kk]; th=B.max(); up=a[i]; lo=th-b[k]; lst=np.sort(np.r_[a,th-b])
        else:
            B=a_[i_//kk*kk:(i_//kk+1)*kk]; th=B.min(); up=b_[k_]; lo=d[x]-th; lst=np.sort(np.r_[b_,d-th])
        iu=np.searchsorted(lst,up); il=np.searchsorted(lst,lo); r=iu-il-1; nb+=1
        if not lo<up or r>4*K: f+=1; continue
        R=0 if r==0 else 2**int(math.log2(r)); ps=max(1,R//4)
        if iu//ps<=il//ps: f+=1
        maxp=max(maxp,iu//ps-il//ps)
print("block tests",nb,"fail",f,"max piece distance",maxp)
