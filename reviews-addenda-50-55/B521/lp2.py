# necessary-condition LP for long words: points a on W={v1=al*v2} with f=p=p*, points b on V={v1=be*v2} with g=q=q*. B521
import numpy as np,sys,time
from scipy.optimize import linprog
def lp(word,H,al,be,T):
    r=len(word); v=np.array([[ (al if c=='a' else be)*h,h] for c,h in zip(word,H)])
    N=8+3*r+1; M=N-1   # p1 p2 p0 kap | q1 q2 q0 kap' | per point: val, g1,g2 | m
    def val(i,kind): # row for f (kind 0) / g at point i
        z=np.zeros(N)
        own=(word[i]=='a')==(kind==0)
        if own: o=0 if kind==0 else 4; z[o]=v[i,0]; z[o+1]=v[i,1]; z[o+2]=1
        else: z[8+3*i]=1
        return z
    U=[val(i,0) for i in range(r)]; Wv=[val(i,1) for i in range(r)]
    A=[];b=[]
    def le(row,m=1.0): # row<= -m*margin
        z=row.copy(); z[M]+=m; A.append(z); b.append(0)
    ea=np.zeros(N)
    # kap>=m, kap'>=m : p*=p+kap*(1,-al), q*=q+kap'*(1,-be)
    def g(o): z=np.zeros(N); z[o]=1; return z
    for o in (0,1,4): le(-g(o),1e-6)
    le(g(5),1e-6)
    le(-(g(0)+g(3)),1e-6); le(-(g(1)-al*g(3)),1e-6); le(-(g(4)+g(7)),1e-6); le(g(5)-be*g(7),1e-6)
    le(-g(3),1e-6); le(-g(7),1e-6)
    for i in range(r):
        k=8+3*i
        le(-g(k+1),1e-6)
        if word[i]=='a': le(g(k+2),1e-6)   # g-gradient
        else: le(-g(k+2),1e-6)
        for j in range(r):
            if i==j: continue
            d=v[j]-v[i]
            own,oth,VO,VX=(0,4,U,Wv) if word[i]=='a' else (4,0,Wv,U)
            # other function: supergradient at i
            z=VX[j]-VX[i]; z[k+1]-=d[0]; z[k+2]-=d[1]; le(z)
            # own function: both pieces are >= at j
            if word[j]!=word[i]:
                z=VO[j].copy(); z[own]-=v[j,0]; z[own+1]-=v[j,1]; z[own+2]-=1; le(z)
                z=z.copy(); L=(v[j,0]-(al if own==0 else be)*v[j,1]); z[M]=0; z[own+3]-=L; le(z)
            le(U[j]-U[i]+T[i]*(Wv[j]-Wv[i]))
    bd=[(-1,1) if k in(0,1,3) else (-50,50) for k in range(N)]; bd[M]=(-1,1)
    c=np.zeros(N); c[M]=-1
    R=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=bd,method='highs')
    return (R.x[M] if R.status==0 else -9),R.x
def geo(word,k,rng):
    r=len(word); lo=-np.sort(np.exp(rng.uniform(-3,3,k)))[::-1]; hi=np.sort(np.exp(rng.uniform(-3,3,r-k)))
    s=np.exp(rng.uniform(-2,1.5)); c=rng.uniform(-2,2)
    return [np.concatenate([lo,hi]),c,c-s,np.sort(np.exp(rng.uniform(-2.5,2.5,r)))[::-1]]
def mut(G,k,rng,sz):
    H,al,be,T=G; H=H*np.exp(sz*rng.normal(size=len(H))*(rng.random(len(H))<.4)); H=np.concatenate([np.sort(H[:k]),np.sort(H[k:])])
    T=np.sort(T*np.exp(sz*rng.normal(size=len(T))*(rng.random(len(T))<.4)))[::-1]
    if rng.random()<.4: al+=sz*rng.normal(); be=min(al-1e-2,be+sz*rng.normal())
    return [H,al,be,T]
def search(word,k,Tm,rng):
    t0=time.time(); n=0; best=-9; hits=0; GB=None
    while time.time()-t0<Tm:
        G=geo(word,k,rng); m,_=lp(word,*G); n+=1; stall=0; sz=.6
        while stall<40 and time.time()-t0<Tm:
            G2=mut(G,k,rng,sz); m2,_=lp(word,*G2); n+=1
            if m2>m: G,m=G2,m2; stall=0
            else: stall+=1; sz=max(.03,sz*.95)
            if m>1e-5: break
        if m>best: best,GB=m,G
        if m>1e-5: hits+=1; break
    return n,best,hits,GB
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); r=int(sys.argv[2]); Tm=float(sys.argv[3]); 
    for st in 'ab':
        w=''.join(('ab' if st=='a' else 'ba')[i%2] for i in range(r))
        for k in range(max(0,r-5),min(5,r)+1):
            lo,hi=w[:k],w[k:]
            n,b,h,G=search(w,k,Tm,rng)
            print(w,'below',k,'LPs',n,'best margin %.2e'%b,'FOUND' if h else '', flush=True)
