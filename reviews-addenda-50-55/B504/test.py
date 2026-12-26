import numpy as np, time
from itertools import combinations
rng=np.random.default_rng(504); t0=time.time()
st=dict(sys=0,fact1bad=0,cross=np.zeros(8,int),labels=0,ev=np.zeros(3,int),evbad=0,rr=0,rrbad=0,tl=0,tlbad=0,maxcell=0)
X=np.linspace(-4,4,1601)
while time.time()-t0<40:
    na,nq,nx=rng.integers(3,9,3); R=rng.choice([.3,1,3])
    def fam(n,ylo,yhi,c):  # affine: gx X+gy Y+c0, tangent planes of a concave bowl
        u=rng.uniform(-2.5,2.5,n); y=rng.uniform(ylo,yhi,n)
        return np.c_[-u*R,y,c*u*u*R/2+rng.normal(0,.15,n)]
    P=fam(na,.05,1.5,1);Q=fam(nq,.05,1.5,1);W=-fam(nx,.05,1.5,1); a2=rng.uniform(-.4,.4,na);t=rng.uniform(.5,2.5,nx)
    s=t[None]-a2[:,None]
    # zero height of p+s q-w along Y, for each a,q,x ; E=min_q => zero of E = max over q of zeros
    G=P[:,None,None,:]+s[:,None,:,None]*Q[None,:,None,:]-W[None,None,:,:]   #a,q,x,3
    assert (G[...,1]>0).all()
    Z=-(G[...,0,None]*X+G[...,2,None])/G[...,1,None]   # a,q,x,X
    B=Z.max(1)                      # a,x,X
    Fz=B.max(0); gam=Fz.min(0)      # F_x=min_a E => zero=max_a ; Gamma=max_x F => min_x
    lx=Fz.argmin(0); idx=np.arange(len(X)); la=B[:,lx,idx].argmax(0)
    g=Q[:,0,None]*X+Q[:,1,None]*gam+Q[:,2,None]; lq=g.argmin(0)
    st['sys']+=1
    # independent labels straight from f,g,F
    gv=g.min(0); f=(P[:,0,None]*X+P[:,1,None]*gam+P[:,2,None]-a2[:,None]*gv)
    F=f.min(0)+t[:,None]*gv-(W[:,0,None]*X+W[:,1,None]*gam+W[:,2,None])
    assert abs(F.max(0)).max()<1e-8
    st['fact1bad']+=int((f.argmin(0)!=la).mean()>.01)
    st['fact1bad']+=int((gam>B[la,:,idx].T+1e-9).any())+int((gam<B[:,lx,idx]-1e-9).any())
    C=B.reshape(na*nx,-1)
    for i,j in combinations(range(len(C)),2):
        d=C[i]-C[j]; d=np.sign(d[abs(d)>1e-10]); st['cross'][min(7,(d[1:]!=d[:-1]).sum())]+=1
    # members: labels in random order -> linear family
    lab={}
    for k in rng.permutation(len(X)): lab.setdefault((la[k],lq[k],lx[k]),k)
    st['labels']+=len(lab); fm=[];us=set()
    for (a,q,x),k in lab.items():
        e={('aq',a,q),('ax',a,x),('qx',q,x)}
        if not e&us: us|=e; fm.append((k,a,q,x))
    fm.sort()
    cells={}
    for m in fm: cells.setdefault(m[2],[]).append(m)
    for c in cells.values():
        st['maxcell']=max(st['maxcell'],len(c))
        ab=lambda l,i,k: gam[l[0]]>B[i[1],k[3],l[0]]+1e-10
        be=lambda l,i,k: gam[l[0]]<B[i[1],k[3],l[0]]-1e-10
        def cr(b1,b2):
            lo,hi=c[0][0],c[-1][0]; d=(B[b1]-B[b2])[lo:hi+1]; return d.min()<0<d.max()
        for i in c:
            for k in c:
                if i is k: continue
                for l in c:
                    if l in(i,k): continue
                    if i[0]<l[0] and ab(l,i,k) and ab(i,l,k): st['ev'][0]+=1; st['evbad']+=not cr((i[1],k[3]),(l[1],k[3]))
                    if k[0]<l[0] and be(l,i,k) and be(k,i,l): st['ev'][1]+=1; st['evbad']+=not cr((i[1],k[3]),(i[1],l[3]))
                    for h in c:
                        if h in(i,k,l): continue
                        if ab(l,i,k) and be(h,i,k): st['ev'][2]+=1; st['evbad']+=not cr((i[1],k[3]),(l[1],h[3]))
    rk=-Q[:,1]; full=sorted((k,)+l for l,k in lab.items())
    kmin={};kmax={}
    for m in full: kmin.setdefault(m[2],m[0]); kmax[m[2]]=m[0]
    for b,c in combinations(full,2):
        if b[3]==c[3] and b[2]!=c[2]:
            hi=c if rk[c[2]]>rk[b[2]] else b
            if (hi is c and kmin[c[2]]<b[0]) or (hi is b and kmax[b[2]]>c[0]):
                for z in full:
                    if b[0]<z[0]<c[0]: st['rr']+=1; st['rrbad']+=rk[z[2]]>rk[hi[2]]
        if b[1]==c[1]:
            for q in kmin:
                if kmin[q]<=b[0] and kmax[q]>=c[0] and rk[q]<min(rk[b[2]],rk[c[2]]):
                    for z in full:
                        if b[0]<z[0]<c[0]: st['tl']+=1; st['tlbad']+=rk[z[2]]<rk[q]
print(st)
