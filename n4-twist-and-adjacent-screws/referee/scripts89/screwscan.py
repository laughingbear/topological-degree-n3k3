import sys,math,random; sys.path.insert(0,'/home/claude/review89/rev')
from core89 import *
r=random.Random(3)
def screw(V,a,b,M=10**6,eps=50):
    return [tuple(int(round(M*c))+r.randint(-eps,eps) for c in (math.cos(2*math.pi*a*j/V),math.sin(2*math.pi*a*j/V),math.cos(2*math.pi*b*j/V),math.sin(2*math.pi*b*j/V))) for j in range(1,V+1)]
for V in (12,14):
    for a in range(1,V):
        for b in range(1,V):
            if math.gcd(math.gcd(a,b),V)!=1: continue
            G=screw(V,a,b)
            try:
                S=twist(G); A,B=AB_(G)
                q=(x_(G),x2_(G),x_(S),x2_(S)); 
            except Deg: continue
            print(V,(a,b),'x,x2,x*,x2*',q,'A',sorted(set(A)),'B',sorted(set(B)),'x+2x2*',q[0]+2*q[3],'x*+2x2',q[2]+2*q[1])
