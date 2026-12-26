# transfer (*) : exact integers. claim for one T with zT>=4L+10, k=zT/2: R_k(v)<=2R_T(u), s<=2R_T(u) for every ordered pair of corners
import random,time,bisect,math
from collections import defaultdict
def R(S,i,k):
    if i-k<0 or i+k>=len(S): return None
    return max(S[i]-S[i-k],S[i+k]-S[i])
def test(rng,bug=False):
    L=rng.randint(1,3); z=rng.choice([.15,.2,.3]); T=math.ceil((4*L+10)/z)+rng.randint(0,10)
    # irregular multi-scale group: phi(i,j)=i*A+j*B with j-gaps chosen irregularly (monotone map of 2-dim box) 
    m=rng.randint(1,4);n1=rng.randint(150,260)//m+1
    B=1000;A=B*n1*rng.randint(3,40)
    noise=rng.choice([0,50,300])
    f=lambda c,off:sorted(4*(i*A+j*B+rng.randint(-noise,noise))+off for i in range(m*c) for j in range(n1*c) )
    a=f(1,0);b=f(1,1);
    d=[v-4*rng.choice([500,900]) for v in f(2,2)] if noise else [v-4*500 for v in f(2,2)]
    d=sorted(set(d)); 
    n=len(a)
    M={};uq=set();up=set()
    cnt=lambda S,lo,hi: max(0,bisect.bisect_left(S,hi)-bisect.bisect_right(S,lo))
    order=[(p,q) for p in range(n) for q in range(len(b))];rng.shuffle(order)
    byqx={};bypx={}
    for p,q in order[:rng.choice([len(order),len(order)//2])]:
        t=a[p]+b[q]; h=bisect.bisect_left(d,t)-1
        c=[x for x in range(h,max(-1,h-L-1),-1) if (q,x) not in byqx and (p,x) not in bypx]
        rng.shuffle(c)
        for x in c:
            s=t-d[x]
            if max(cnt(a,a[p]-s,a[p]),cnt(b,b[q]-s,b[q]),cnt(d,d[x],d[x]+s))<=L:
                M[p,q]=x;byqx[q,x]=p;bypx[p,x]=q;break
    G=(a,b,d); k=math.ceil(z*T/2)if not bug else 3*T; tot=bad=tots=bads=0
    # lines: fixed corner -> set of moved indices
    line=defaultdict(list)
    for (p,q),x in M.items():
        t=(p,q,x)
        for u in range(3):
            for w in range(3):
                if u!=w: line[u,w,t[w]].append(t[u])
    for v in line.values(): v.sort()
    items=list(M.items());rng.shuffle(items)
    for (p,q),x in items[:1500]:
        t=(p,q,x)
        for u in range(3):
            for w in range(3):
                if u==w: continue
                Lw=line[u,w,t[w]];blk=t[u]//T
                lo=bisect.bisect_left(Lw,blk*T);i=bisect.bisect_left(Lw,t[u]);hi=bisect.bisect_left(Lw,blk*T+T)
                if i-lo<z*T or hi-1-i<z*T: continue
                ru=R(G[u],t[u],T)
                if ru is None: continue
                v=3-u-w; rv=R(G[v],t[v],k)
                tot+=1
                if rv is None or rv>2*ru: bad+=1
                s=a[p]+b[q]-d[x];tots+=1
                if s>2*ru: bads+=1
    return len(M),n,tot,bad,bads
for bug in (0,1):
    rng=random.Random(3);t=time.time();S=[0]*4
    while time.time()-t<(45 if not bug else 20):
        r=test(rng,bug);S=[S[0]+1,S[1]+r[2],S[2]+r[3],S[3]+r[4]]
    print('control k=3T' if bug else 'true','families',S[0],'tests',S[1],'fail',S[2],'s fail',S[3])
