# torus records and screw polygons: all quantities, slacks of (I),(II),(III), Theorem B, type-count errors
import random, math, sys
from core import *; from selfq import *
rng=random.Random(2026)
def curve(V,a,b,S=10**7,noise=3):
    P=[]
    for k in range(V):
        t=2*math.pi*k/V
        P.append(tuple(int(round(S*f))+rng.randint(-noise,noise) for f in (math.cos(a*t),math.sin(a*t),math.cos(b*t),math.sin(b*t))))
    return P
def report(tag,V,P):
    for _ in range(5):
        try: R=analyse(P,rng); break
        except Degenerate: P=[tuple(x+rng.randint(-2,2) for x in p) for p in P]
    else: print(tag,"degenerate"); return None
    x,y,z,wt,a,b=R['x'],R['y'],R['z'],R['wt'],R['a'],R['b']; N0=V*(V-3)//2
    if x<0: x,y,z,wt=-x,-y,-z,-wt  # mirror convention x>=0 (all lk flip together)
    T=R['T']; g=lambda k:T.get(k,0)
    s=1 if R['x']>=0 else -1
    terr=(s*g('13')-y, s*g('mix')+2*z, s*g('ee')-wt/2)
    III=x+abs(y)+2*abs(z)+abs(wt)/2-N0
    print(f"{tag:14s} V={V:2d} x={x:4d} y={y:4d} z={z:4d} wt={wt:4d} a={a:6.1f} b={b:6.1f} | (Ia) {abs(2*x-2*y)-a:6.1f} (Ib) {abs(2*x-z)-a:6.1f} (II) {abs(2*z-wt)-2*b:6.1f} (III) {III:6.1f} | ThB x-V2/4-wt/4 {x-V*V/4-wt/4:7.2f} | Terr {terr} maxB {max(R['B'])}")
    return R
which=sys.argv[1] if len(sys.argv)>1 else 'rec'
if which=='rec':
    for V in range(7,24,2):
        report("torus record",V,curve(V,(V-1)//2,(V-3)//2))
if which=='screw':
    for V in range(7,22):
        for a in range(1,(V+1)//2):
            for b in range(1,a):
                if math.gcd(math.gcd(a,b),V)!=1: continue
                R=report(f"screw({a},{b})",V,curve(V,a,b))
                if R: print(f"      prediction ab={a*b}  z~{-2*b*(V/2-a):.1f}  wt/2~{2*(V/2-a)*(V/2-b):.1f}")
