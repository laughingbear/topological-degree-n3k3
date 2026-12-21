"""G8: adversarial hill climb (own exact code). obj 'Z': maximise x2-b-V/2 s.t. x>=1, x2*>=1.
   obj 'min': maximise min(x2,x2*) s.t. x>=1.  obj 'Zfree': maximise x2 - b - V/2 s.t. x2*>=1 only (x any sign, oriented x>=0 by mirror)."""
import sys,random,json,time; sys.path.insert(0,'/home/claude/review88/rev')
from core import *; from q88 import *
START=sys.argv[5] if len(sys.argv)>5 else None
V=int(sys.argv[1]); obj=sys.argv[2]; secs=float(sys.argv[3]); seed=int(sys.argv[4])
rng=random.Random(seed)
def ev(G):
    try:
        x=xx(G)
        if x<0: G=[(-p[0],)+tuple(p[1:]) for p in G]; x=-x     # mirror to x>=0 (orientation-reversing)
        X2=x2(G); S=flip_odd(G); X2s=x2(S); A,B,_=AB(G)
    except Deg: return None
    b2=sum(B); Z2=2*X2-b2-V   # = 2(x2-b-V/2)
    if obj=='Z':  sc = Z2 if (x>=1 and X2s>=1) else -10**4+min(x-1,0)+min(X2s-1,0)
    elif obj=='min': sc = min(X2,X2s) if x>=1 else -10**4+x
    else: sc = Z2 if X2s>=1 else -10**4+X2s
    return dict(G=G,x=x,x2=X2,x2s=X2s,b=b2/2,Zs=Z2/2,sc=sc)
best=None; t0=time.time(); its=0; restarts=0
while time.time()-t0<secs:
    restarts+=1
    G=[tuple(p) for p in json.load(open(START))['G']] if (START and restarts==1) else [tuple(rng.randint(-10**6,10**6) for _ in range(4)) for _ in range(V)]
    cur=ev(G)
    if cur is None: continue
    stall=0
    while time.time()-t0<secs and stall<4000:
        its+=1; H=list(cur['G']); k=rng.randrange(V); s=rng.choice([0.01,0.03,0.1,0.3,1.0])
        m=max(abs(c) for c in H[k]); H[k]=tuple(int(c+s*rng.gauss(0,1)*m) for c in H[k])
        e=ev(H)
        if e is None: continue
        if e['sc']>=cur['sc']:
            stall = 0 if e['sc']>cur['sc'] else stall+1; cur=e
        else: stall+=1
    if best is None or cur['sc']>best['sc']:
        best=cur; print(json.dumps({k:v for k,v in best.items() if k!='G'}|{'t':int(time.time()-t0)}),flush=True)
print(json.dumps({'done':True,'V':V,'obj':obj,'its':its,'restarts':restarts,'best':best}),flush=True)
