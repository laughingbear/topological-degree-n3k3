import numpy as np, itertools, time
rng=np.random.default_rng(5); t0=time.time()
st=dict(sys=0,mem=0,f1=0,f1bad=0,pairs=0,maxcross=0,ev1=0,ev2=0,ev3=0,evbad=0,tl=0,tlbad=0,rr=0,rrbad=0,low=0,mid=0,high=0)
Xs=np.linspace(-6,6,6001)
while time.time()-t0<45:
    n=int(rng.integers(5,10)); st['sys']+=1
    # affine = (cx,cy,c0); tangent planes of concave functions + noise so many are active
    def tang(m,yr):
        u=rng.uniform(-4,4,m); v=rng.uniform(-3,3,m)
        return np.c_[-2*u*.5,-yr*v,.5*u*u+yr*v*v/2+rng.normal(0,.3,m)]
    P=tang(n,.3); Q=tang(n,.3); a2=rng.uniform(-.3,.3,n); t=rng.uniform(.5,2,n); s=t[None,:]-a2[:,None]
    W=np.c_[rng.normal(0,2,n),np.zeros(n),rng.normal(0,1.5,n)]
    # DIR: slope p + s q - w > 0 for all
    low=(P[:,None,1][:,:,None]+s[:,:,None]*Q[None,None,:,1]).min((0,2)); W[:,1]=low-rng.uniform(.05,1.5,n)
    co=P[:,None,None,:]+s[:,:,None,None]*Q[None,None,:,:]-W[None,:,None,:]
    assert co[...,1].min()>0
    roots=-(co[...,0,None]*Xs+co[...,2,None])/co[...,1,None]   # a,x,q,X
    B=roots.max(2)                                             # a,x,X
    Y=B.max(0).min(0); ix=B.max(0).argmin(0)
    gq=Q[:,0,None]*Xs+Q[:,1,None]*Y+Q[:,2,None]; iq=gq.argmin(0); g=gq.min(0)
    fa=P[:,0,None]*Xs+P[:,1,None]*Y+P[:,2,None]-a2[:,None]*g; ia=fa.argmin(0)
    # members: middle grid point of each maximal run, run length>=3
    lab=ia*10000+iq*100+ix; cut=np.r_[0,np.nonzero(np.diff(lab))[0]+1,len(Xs)]
    M=[((c+d)//2,ia[c],iq[c],ix[c]) for c,d in zip(cut[:-1],cut[1:]) if d-c>=3]
    st['mem']+=len(M)
    for (k,a,q,x) in M:
        o=np.arange(n)
        st['f1']+=2*n-2
        st['f1bad']+=(B[a,o!=x,k]<Y[k]-1e-9).sum()+(B[o!=a,x,k]>Y[k]+1e-9).sum()
    F=B.reshape(n*n,-1)
    for i in range(n*n):
        sg=np.sign(F[i]-F[i+1:]); c=(sg[:,1:]*sg[:,:-1]<0).sum(1); st['pairs']+=len(c)
        if len(c): st['maxcross']=max(st['maxcross'],int(c.max()))
    # Lemma 3 events on greedy matching (distinct a, distinct x)
    for _ in range(3):
        ua=set();ux=set();Z=[]
        for j in rng.permutation(len(M)):
            k,a,q,x=M[j]
            if a in ua or x in ux: continue
            ua.add(a);ux.add(x);Z.append(M[j])
        m=len(Z); y=[Y[z[0]] for z in Z]
        ab=lambda l,i,k: y[l]>B[Z[i][1],Z[k][3],Z[l][0]]
        def cr(c,d,k1,k2): 
            D=B[c[0],c[1]]-B[d[0],d[1]]; return D[k1]*D[k2]<0
        for i in range(m):
            for k in range(m):
                if i==k: continue
                al=sum(not ab(l,i,k) for l in range(m))/m
                st['low' if al<1/16 else 'high' if al>15/16 else 'mid']+=1
                for l in range(m):
                    if l not in(i,k):
                        if ab(l,i,k) and ab(i,l,k):
                            st['ev1']+=1; st['evbad']+=not cr((Z[i][1],Z[k][3]),(Z[l][1],Z[k][3]),Z[i][0],Z[l][0])
                        if not ab(l,i,k) and not ab(k,i,l):
                            st['ev2']+=1; st['evbad']+=not cr((Z[i][1],Z[k][3]),(Z[i][1],Z[l][3]),Z[k][0],Z[l][0])
                    for h in range(m):
                        if l!=h and ab(l,i,k) and not ab(h,i,k):
                            st['ev3']+=1; st['evbad']+=not cr((Z[i][1],Z[k][3]),(Z[l][1],Z[h][3]),Z[l][0],Z[h][0])
    # cells C_q over X: [lo,hi] in Y
    lo=np.full((n,len(Xs)),-np.inf); hi=np.full((n,len(Xs)),np.inf)
    for q in range(n):
        for r in range(n):
            if r==q: continue
            d=Q[r]-Q[q]; v=-(d[0]*Xs+d[2])/d[1]     # need d.z>=0
            if d[1]>0: lo[q]=np.maximum(lo[q],v)
            else: hi[q]=np.minimum(hi[q],v)
    for z1,z2 in itertools.combinations(M,2):
        k1,k2=z1[0],z2[0]
        if z1[1]==z2[1]:
            for q in range(n):
                if lo[q,k1]<=hi[q,k1]<Y[k1]-1e-9 and lo[q,k2]<=hi[q,k2]<Y[k2]-1e-9:
                    ks=np.arange(k1+1,k2); 
                    # strongest: c_i as high as possible
                    seg=hi[q,k1]+(hi[q,k2]-hi[q,k1])*(ks-k1)/(k2-k1)
                    st['tl']+=1; st['tlbad']+=bool((Y[ks]<seg-1e-9).any())
        if z1[3]==z2[3] and z1[2]!=z2[2]:
            r=-Q[:,1]; b,c=z1[2],z2[2]
            if r[c]>r[b]: ok=any(z[2]==c and z[0]<k1 for z in M)
            else: ok=any(z[2]==b and z[0]>k2 for z in M)
            if ok:
                st['rr']+=1; st['rrbad']+=any(k1<z[0]<k2 and r[z[2]]>max(r[b],r[c]) for z in M)
print(st)
