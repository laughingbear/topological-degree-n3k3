import sys,math,random,itertools; sys.path.insert(0,'/home/claude/review89/rev')
from core89 import *
r=random.Random(99)
def screw(V,a,b,M=10**6,eps=40):
    return [tuple(int(round(M*c))+r.randint(-eps,eps) for c in (math.cos(2*math.pi*a*j/V),math.sin(2*math.pi*a*j/V),math.cos(2*math.pi*b*j/V),math.sin(2*math.pi*b*j/V))) for j in range(1,V+1)]
for V in (16,20,24):
    k=V//4; G=screw(V,k,k+1)
    gen=all(det4(*[G[i] for i in c])!=0 for c in itertools.combinations(range(V),4))
    x=x_(G); x2s=x2_(twist(G)); 
    print('screw(%d;%d,%d)'%(V,k,k+1),'generic',gen,'x',x,'x2*',x2s,'x+2x2*',x+2*x2s,'x+1.5x2*',x+1.5*x2s,'V^2/4',V*V/4,
          'pattern k(k+1),2k(k-1):',(k*(k+1),2*k*(k-1)),flush=True)
    if V==16: print('coords',G)
