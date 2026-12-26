import random,math,sys,time
from collections import defaultdict
def cls(m,L0=8):
    K=L0
    while 2*K<=m: K*=2
    return K
def run(rng,n,bug=False):
    U=rng.choice([10**4,10**6,10**7])
    mode=rng.randint(0,2)
    def G(lo,hi,k):
        if mode==0: return sorted(rng.sample(range(lo,hi),k))
        s=set()
        while len(s)<k:
            c=rng.randint(lo,hi)
            for _ in range(rng.randint(1,8)): s.add(c+rng.randint(0,(hi-lo)//(k*4)+20))
        return sorted(rng.sample(sorted(s),k))
    np_,nq,nx=[rng.randint(n//3,n) for _ in range(3)]
    a=[4*t for t in G(-U,U,np_)];b=[4*t+1 for t in G(-U,U,nq)];d=[4*t+2 for t in G(-U,U,nx)]  # a+b=1, d=2 mod 4: no ties
    st=dict(tr=0,sign=0,deg=0,r=0,miss=0,maxdeg=0,blocks=0)
    seen=set()
    import bisect
    cnt=lambda S,lo,hi: max(0,bisect.bisect_left(S,hi)-bisect.bisect_right(S,lo))
    for _ in range(250):
        p,q,x=rng.randrange(np_),rng.randrange(nq),rng.randrange(nx); s=a[p]+b[q]-d[x]
        if s<=0: continue
        D=[cnt(a,a[p]-s,a[p]),cnt(b,b[q]-s,b[q]),cnt(d,d[x],d[x]+s)]
        M=max(D)
        if M<8: continue
        K=cls(M);k=K//2;st['tr']+=1
        if math.ceil(np_/k)>4*n/K or math.ceil(nx/k)>4*n/K: st['blocks']+=1
        w=D.index(M)
        if w==0:   # block of P
            B=a[(p//k)*k:(p//k)*k+k];th=B[0] if not bug else B[-1]
            up=[(v,'u',i) for i,v in enumerate(b)];dn=[(v-th,'l',i) for i,v in enumerate(d)];iu,il=q,x
        elif w==1:
            B=b[(q//k)*k:(q//k)*k+k];th=B[0] if not bug else B[-1]
            up=[(v,'u',i) for i,v in enumerate(a)];dn=[(v-th,'l',i) for i,v in enumerate(d)];iu,il=p,x
        else:
            B=d[(x//k)*k:(x//k)*k+k];th=B[-1] if not bug else B[0]
            up=[(v,'u',i) for i,v in enumerate(a)];dn=[(th-v,'l',i) for i,v in enumerate(b)];iu,il=p,q
        Li=sorted(up+dn);pos={(t[1],t[2]):j for j,t in enumerate(Li)}
        r=pos[('u',iu)]-pos[('l',il)]-1
        if r<0 or r>4*K: st['r']+=1; continue
        R=0
        if r>0:
            R=1
            while 2*R<=r: R*=2
        ell=max(1,R//4)
        cu,cl=pos[('u',iu)]//ell,pos[('l',il)]//ell
        if cu<=cl: st['miss']+=1
        st['maxdeg']=max(st['maxdeg'],cu-cl)
        Qc=[t for t in Li[cu*ell:(cu+1)*ell] if t[1]=='u'];Xc=[t for t in Li[cl*ell:(cl+1)*ell] if t[1]=='l']
        # all signs in box
        ok=True
        for t in Qc:
            for y in Xc:
                for e in (B[0],B[-1]):
                    if w==0: z=e+b[t[2]]-d[y[2]]
                    elif w==1: z=e+a[t[2]]-d[y[2]]
                    else: z=a[t[2]]+b[y[2]]-e
                    if z<=0: ok=False
        if not ok: st['sign']+=1
    return st
for bug in (False,True):
    rng=random.Random(5);t=time.time();T=defaultdict(int);mx=0
    while time.time()-t<25:
        s=run(rng,rng.randint(20,300),bug)
        mx=max(mx,s.pop('maxdeg'))
        for k in s:T[k]+=s[k]
    print('control(wrong th)' if bug else 'true',dict(T),'max piece distance',mx)
