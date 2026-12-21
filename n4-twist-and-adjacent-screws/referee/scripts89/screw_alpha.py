import sys,math,random; sys.path.insert(0,'/home/claude/review89/rev')
from fast import quant, minors_ok
from fractions import Fraction as Fr
r=random.Random(4)
def screw(V,a,b,M=3500,eps=6):
    return [tuple(int(round(M*c))+r.randint(-eps,eps) for c in (math.cos(2*math.pi*a*j/V),math.sin(2*math.pi*a*j/V),math.cos(2*math.pi*b*j/V),math.sin(2*math.pi*b*j/V))) for j in range(1,V+1)]
def get(V,a,b):
    for t in range(5):
        G=screw(V,a,b)
        if minors_ok(G):
            q=quant(G)
            if q: return q
    return None
print('family screw(V;r,r+1): V r | x x2 x* x2* | value x*+2x2 vs V^2/4 | critical alpha for Gamma*: (V^2/4-x*)/x2')
for V in range(12,41,4):
    for rr in range(1,V//2-1):
        q=get(V,rr,rr+1)
        if not q: print(V,rr,'deg'); continue
        x,x2,xs,x2s,s=q
        ac = Fr(V*V,4)-xs
        print(V,rr,'|',x,x2,xs,x2s,'|',xs+2*x2,V*V//4,'| alpha_c',float(ac/x2) if x2>0 else None)
# global min critical alpha over all screws, both polygons, both orientations
print('min critical alpha over all screw(V;a,b):')
for V in range(8,33,2):
    best=None
    for a in range(1,V):
        for b in range(1,V):
            if a==b: continue
            q=get(V,a,b)
            if not q: continue
            x,x2,xs,x2s,s=q
            for X,Y in ((x,x2s),(xs,x2)):
                for sgn in (1,-1):
                    X1,Y1=sgn*X,sgn*Y
                    if Y1>0:
                        ac=(Fr(V*V,4)-X1)/Y1
                        if best is None or ac<best[0]: best=(ac,(a,b),(X1,Y1))
    print(V,'alpha_c=%.4f'%float(best[0]),best[1],'(x,x2*)=',best[2],flush=True)
