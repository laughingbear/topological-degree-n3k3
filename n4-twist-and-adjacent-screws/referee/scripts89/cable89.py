import sys,random,json; sys.path.insert(0,'/home/claude/review89/rev')
from core89 import *
r=random.Random(77)
def cable(G,m,offs):
    V=len(G); return [tuple(10**4*c+o for c,o in zip(G[j],offs[(k,j)])) for k in range(m) for j in range(V)]
for name,m in [('screw14',2),('F14_0.7',2),('F18_0.7',2),('sig14',2),('S14_1.0',2),('F14_0.5',3)]:
    G=[tuple(v) for v in json.load(open('/home/claude/review89/data/%s.json'%name))['G']]; V=len(G)
    offs={(k,j):tuple(r.randint(-1,1)*r.randint(0,max(abs(t) for t in G[j])) for _ in range(4)) for k in range(m) for j in range(V)}
    C=cable(G,m,offs)
    S=twist(G); offs_s={(k,j):(neg(o) if (j+1)%2==1 else o) for (k,j),o in offs.items()}
    commute = twist(C)==cable(S,m,offs_s)
    base=(x_(G),x2_(G),x_(S),x2_(S)); cab=(x_(C),x2_(C),x_(twist(C)),x2_(twist(C)))
    print(name,'m',m,'twist commutes with cable:',commute,'base',base,'cable',cab,'ratio m^2 ok:',all(c==m*m*b for c,b in zip(cab,base)),flush=True)
