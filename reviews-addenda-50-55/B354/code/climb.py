import random,sys,time,math,json
from b354 import *
def ok(P,Q,X): return all(p[0]>0 and p[1]>0 for p in P) and all(q[0]>0 and q[1]<0 for q in Q) and all(x[0]>0 for x in X)
def score(P,Q,X):
    try: ev,st=full(P,Q,X,0.0103)
    except (Degenerate,AssertionError,ZeroDivisionError): return -1,None
    b,F,G=runs(ev)
    if b[0]==0: return 0.001*len(ev),b
    return b[0]+0.03*min(len(F[b[1]]),20)+0.03*min(len(G[b[2]]),20)+0.0005*len(ev),b
def rat(L): return [tuple(Fr(z) for z in r) for r in L]
if __name__=='__main__':
    seed=int(sys.argv[1]);T=float(sys.argv[2]);R=random.Random(seed);t0=time.time();top=(0,)
    rec=defaultdict(int); tot=defaultdict(int)
    while time.time()-t0<T:
        n,m,h=R.randint(2,8),R.randint(2,8),R.randint(4,22)
        g=lambda s:R.gauss(0,s)
        P=[(3+g(.8),3+g(.8),g(.5)) for _ in range(n)];Q=[(3+g(.8),-3+g(.8),g(.5)) for _ in range(m)]
        X=[]
        for _ in range(h):
            u=R.uniform(-6,6);sl=math.exp(u/8); X.append((1/sl,u+(-u-u*u/16)/sl))
        if not ok(P,Q,X): continue
        s,b=score(P,Q,X);last=0;it=0
        while it-last<2500 and time.time()-t0<T:
            it+=1; C=[list(P),list(Q),list(X)]
            for _ in range(R.choice([1,1,2,3])):
                k=R.randrange(3);i=R.randrange(len(C[k]));sg=10**R.uniform(-4,0.2);r=list(C[k][i])
                if k==2 and R.random()<.5: # tilt a hub about a point of its line
                    u=R.uniform(-6,6); v=(r[1]-u)/r[0]; r[0]*=math.exp(R.gauss(0,sg)); r[1]=u+r[0]*v
                elif k<2 and R.random()<.5:
                    v=(R.gauss(0,1),R.gauss(0,1.5)); d1,d2=R.gauss(0,sg),R.gauss(0,sg); r=[r[0]+d1,r[1]+d2,r[2]-d1*v[0]-d2*v[1]]
                else: r[R.randrange(len(r))]+=R.gauss(0,sg)
                C[k][i]=tuple(r)
            if not ok(*C): continue
            s2,b2=score(*C)
            if s2>=s-(0.02 if R.random()<.02 else 0):
                if s2>s+1e-9: last=it
                P,Q,X=C;s,b=s2,b2
        # exact check of the end configuration
        E=(rat(P),rat(Q),rat(X))
        try: ev,st=full(*E,Fr(103,10000)); z=check(*E,ev,st)
        except Degenerate: tot['deg']+=1;continue
        rec[z['runs']]+=1;tot['A']+=z['A'];tot['B']+=z['B'];tot['conf']+=1
        if z['runs']>top[0]:
            top=(z['runs'],z['word'],(n,m,h)); json.dump([[list(map(str,r)) for r in L] for L in E],open(f'top{seed}.json','w'))
            print(seed,round(time.time()-t0),top,flush=True)
    print(seed,'END',dict(rec),dict(tot),top)
