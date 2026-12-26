import random,sys,time
from b354 import *
def gen(R):
    n,m,h=R.randint(3,20),R.randint(3,20),R.randint(3,30); D=1000
    r=lambda a,b:Fr(R.randint(int(a*D),int(b*D)),D)
    kind=R.randint(0,3)
    s=r(.1,1.4); s2=r(.1,1.4); no=R.choice([0,0.002,0.02,0.2]) 
    P=[];Q=[]
    B1=R.choice([.2,1,1.9]); a=r(3,4);b=r(3,4)
    wid=R.choice([.02,.2,1])
    for _ in range(n):
        y=(r(-wid,wid) if wid>.1 else r(-.2,.2)/5,r(-2,2)); P.append((a-s*y[0],b-s*y[1],s*(y[0]**2+y[1]**2)/2+r(-no,no)))
    for _ in range(m):
        y=(r(-wid,wid),r(-2,2)); Q.append((a-s2*y[0],-b-s2*y[1],s2*(y[0]**2+y[1]**2)/2+r(-no,no)))
    # hubs: tangents of a chain g=-u - c u^2 ; f runs over about +-6
    X=[]; c=r(0,.12) if kind else (s+s2)/2/(b*b)+r(-.01,.01)
    if c<0:c=Fr(0)
    for _ in range(h):
        u=r(-7,7); c1=min(c,Fr(7,100)); sl=1+2*c1*u   # -pi'
        if sl<=0: continue
        no2=R.choice([0,0,.01])
        t=1/sl; X.append((t,u+t*(-u-c1*u*u)+r(-no2,no2)))
    return P,Q,X
if __name__=='__main__':
    seed=int(sys.argv[1]);T=float(sys.argv[2]);R=random.Random(seed);t0=time.time()
    tot=defaultdict(int);hist=defaultdict(int);deg=0;mr=0
    while time.time()-t0<T:
        P,Q,X=gen(R)
        if len(X)<2 or min(p[0] for p in P)<=0 or min(p[1] for p in P)<=0 or min(q[0] for q in Q)<=0 or max(q[1] for q in Q)>=0: tot['skip']+=1;continue
        try: ev,st=full(P,Q,X)
        except Degenerate: deg+=1;continue
        s=check(P,Q,X,ev,st)
        for k in 'AB':tot[k]+=s[k]
        tot['conf']+=1;hist[s['runs']]+=1;tot['maxcells']=max(tot['maxcells'],s['cells'])
        fam=family(st);mr=max(mr,fam/(len(P)*len(Q)*len(X))**.5)
        assert fam<=2*len(X)+27*(len(P)*len(Q)*len(X))**.5
    print(dict(tot),'deg',deg,'runs',dict(sorted(hist.items())),'fam/sqrt(PQX) max',round(mr,3))
