"""adversarial: maximise 4|Y0.K| - (n+beta0)c0 and 2 osc - (n+nlong) and |lk| - new bound, over H,spheres,S0,K"""
import sys, random, json, time; sys.path.insert(0,'/home/claude/review80/rev')
from rq import *
seed=int(sys.argv[1]); rng=random.Random(seed); T=time.time()+float(sys.argv[2]); mode=sys.argv[3]
def score(st):
    H,nr,n0,K=st
    try: r=check(H,nr,n0,K,random.Random(1),npts=40 if mode=='osc' else 0)
    except (Deg,AssertionError): return None,None
    if not r['ident']: print('IDENT FAIL',json.dumps(st)); 
    if mode=='y0': s=4*abs(r['y0'])-(len(H)+r['b0'])*r['c0']
    elif mode=='osc': s=2*r['osc_all']-(len(H)+r['nlong'])
    else: s=abs(r['lk'])-r['new']
    return s,r
best=-10**9
while time.time()<T:
    n=rng.randint(4,9); nK=rng.randint(4,10)
    if mode=='lkneg':
        H=[rv(rng) for _ in range(n)]
        K=[tuple(-x*1000+rng.randint(-50,50) for x in v) for v in H]   # pushoff of -H
        nr=[cross3(H[j],H[(j+1)%n],rv(rng)) for j in range(n)]
        m=rng.randrange(n); n0=tuple(1000*a+rng.randint(-3,3) for a in nr[m]); st=[H,nr,n0,K]
    else: st=list(instance(rng,n,nK))
    s,r=score(st)
    if s is None: continue
    for it in range(150):
        if time.time()>T: break
        st2=[list(st[0]),list(st[1]),st[2],list(st[3])]; w=rng.randrange(4)
        if w==0:
            i=rng.randrange(n); st2[0][i]=rv(rng)
            for j in (i-1,i): st2[1][j%n]=cross3(st2[0][j%n],st2[0][(j+1)%n],rv(rng))
            if mode=='lkneg': st2[3]=[tuple(-x*1000+rng.randint(-50,50) for x in v) for v in st2[0]]
        elif w==1: j=rng.randrange(n); st2[1][j]=cross3(st2[0][j],st2[0][(j+1)%n],rv(rng))
        elif w==2 and mode!='lkneg': st2[2]=rv(rng)
        elif mode!='lkneg': i=rng.randrange(len(st2[3])); st2[3][i]=rv(rng)
        s2,r2=score(st2)
        if s2 is not None and s2>=s: st,s,r=st2,s2,r2
    if s>best: best=s; print(json.dumps({'best':s,'n':n,'lk':r['lk'],'c0':r['c0'],'b0':r['b0'],'nlong':r['nlong'],'osc':r['osc_all'],'y0':r['y0']}),flush=True)
print('END best',best)
