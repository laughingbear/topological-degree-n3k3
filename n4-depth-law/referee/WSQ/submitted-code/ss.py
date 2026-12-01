import numpy as np, math
from prof import profile
rng=np.random.default_rng(1)
def gam(t,a,b): return [math.cos(a*t),math.sin(a*t),math.cos(b*t),math.sin(b*t)]
tested=0; bad=0
for V in range(7,20):
    for (p,q) in [(x,y) for x in range(1,(V+1)//2) for y in range(x+1,(V+1)//2)]:
        for trial in range(3):
            C=[[round(1e6*c)+int(rng.integers(-3000*trial,3000*trial+1)) for c in gam(2*math.pi*i/V,p,q)] for i in range(V)]
            try: r=profile(C,exact=False)
            except Exception as e: continue
            if r['q']!=0 and r['p']!=0: continue
            s=1 if r['q']==0 else -1
            deg=s*r['n'][0]; X=s*r['n'][1]; w=[s*x for x in r['w']]; b=r['b']
            tested+=1
            ok = X>=V-3-min(w) and max(w)<=b and 4*deg<=(V+1)*b-(V-3) and sum(w)==4*deg+X
            if not ok: bad+=1; print("BAD",V,p,q,deg,X,w)
            if trial==0 and deg>= (V-1)*(V-3)//8-2: print(f"V={V} (p,q)=({p},{q}) same-sign deg={deg} X={X} w={set(w)} bound={((V+1)*b-(V-3))//4} D={( (V-1)//2)*((V-1)//2-1)//2}")
print("same-sign maps tested",tested,"violations",bad)
