#!/usr/bin/env python3
"""C1 (cut numbers of the trigonometric polygons, certified with 60-digit arithmetic, all cells of the arrangement)
and C3 (|deg C| + |deg C^alt| <= V(V-3)/4, exact integers).   python3 -I c1c3.py maps.json"""
import sys, json, random, itertools, math
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from exactA import det4, degree, all_minors_nonzero, sgn
import mpmath as mp
mp.mp.dps=60
def trig(V,k=3,sign=True):
    out=[]
    for i in range(V):
        t=mp.pi*i/V; s=(-1)**i if sign else 1
        out.append([s*mp.cos(t),s*mp.sin(t),s*mp.cos(k*t),s*mp.sin(k*t)])
    return out
def cutset(C):
    V=len(C); seen={}; mn=None
    for a,b,c in itertools.combinations(range(V),3):
        base=[0]*V
        for x in range(V):
            if x in (a,b,c): continue
            d=det4(C[a],C[b],C[c],C[x]); mn=abs(d) if mn is None else min(mn,abs(d)); base[x]=1 if d>0 else -1
        for f in itertools.product((1,-1),repeat=3):
            s=list(base); s[a],s[b],s[c]=f
            n=sum(1 for i in range(V) if s[i]!=s[(i+1)%V]); seen[n]=seen.get(n,0)+1
    return seen,mn
print("== C1: C_i = (-1)^i gamma(pi i/V), gamma=(cos t, sin t, cos 3t, sin 3t); cut numbers over ALL cells (triples x 8 fills)")
for V in (5,7,9,11,13,15,17,19,21):
    seen,mn=cutset(trig(V)); print(f"V={V}: cut numbers {dict(sorted(seen.items()))}  min|minor|={mp.nstr(mn,5)} (60 digits)  expected only {{{V-3},{V-1}}}: {set(seen)=={V-3,V-1}}",flush=True)
print("== C3")
rng=random.Random(11)
def alt(C): return [[(-1)**i*x for x in r] for i,r in enumerate(C)]
def test(C,u):
    V=len(C); d1=degree(C,u); d2=degree(alt(C),u); return d1,d2
stats={}; viol=0; N=0
for V in (6,8,10,12,14,16):
    best=(0,None)
    for t in range(3000 if V<=10 else (1500 if V<=12 else 600)):
        C=[[rng.randint(-99,99) for _ in range(4)] for _ in range(V)]
        if not all_minors_nonzero(C): continue
        u=[rng.randint(-999,999) for _ in range(4)]
        try: d1,d2=test(C,u)
        except AssertionError: continue
        N+=1; s=abs(d1)+abs(d2)
        if 4*s>V*(V-3): viol+=1; print("VIOLATION",C)
        if s>best[0]: best=(s,(d1,d2))
    print(f"random V={V}: max |deg|+|deg alt| = {best[0]} at (deg,deg alt)={best[1]}; bound V(V-3)/4 = {V*(V-3)/4}",flush=True)
print(f"random maps tested: {N}, violations: {viol}")
# structured: (i) integer-rounded trigonometric polygons with frequency k and step s, (ii) the bundle's even-V maps and their alternations
def trigint(V,k,step,alt_):
    out=[]
    for i in range(V):
        t=math.pi*step*i/V; s=(-1)**i if alt_ else 1
        out.append([round(10**7*s*f) for f in (math.cos(t),math.sin(t),math.cos(k*t),math.sin(k*t))])
    return out
u=[3141,-2718,1618,577]; n=0; best={}
for V in (8,10,12,14,16,18,20):
    for k in (2,3,4,5,7):
        for step in range(1,2*V):
            C=trigint(V,k,step,False)
            if not all_minors_nonzero(C): continue
            try: d1,d2=test(C,u)
            except AssertionError: continue
            n+=1; s=abs(d1)+abs(d2); assert 4*s<=V*(V-3), ("VIOLATION",V,k,step)
            if s>best.get(V,(0,))[0]: best[V]=(s,d1,d2,k,step)
print(f"structured trigonometric family: {n} maps, no violation; best per V (sum, deg, deg alt, k, step):")
for V,b in best.items(): print(f"   V={V}: {b}  bound {V*(V-3)/4}")
M=json.load(open(sys.argv[1]))
for name,C in M.items():
    if len(C)%2==0:
        d1,d2=test(C,u); V=len(C); print(f"   {name}: deg {d1}, deg alt {d2}, sum {abs(d1)+abs(d2)} <= {V*(V-3)/4}: {4*(abs(d1)+abs(d2))<=V*(V-3)}")
