import sys,random,math,json; sys.path.insert(0,'/home/claude/review89/rev')
from core89 import *; from evalq import evaluate
r=random.Random(2026)
fails={}; n=0; mins={'H2':1e9,'H3':1e9,'H3x':1e9}
def screw(V,a,b,M=10**6,eps=30):
    return [tuple(int(round(M*c))+r.randint(-eps,eps) for c in (math.cos(2*math.pi*a*j/V),math.sin(2*math.pi*a*j/V),math.cos(2*math.pi*b*j/V),math.sin(2*math.pi*b*j/V))) for j in range(1,V+1)]
pols=[]
for t in range(250):
    V=r.choice([6,8,10,12,14,16]); pols.append(('rand',[tuple(r.randint(-10**6,10**6) for _ in range(4)) for _ in range(V)]))
# random torus-type polygons (more linking)
for t in range(100):
    V=r.choice([8,10,12,14,16]); a=r.randint(1,V-1); b=r.randint(1,V-1)
    pols.append(('torus%d_%d'%(a,b),screw(V,a,b,eps=3000)))
for name,G in pols:
    try: R=evaluate(G)
    except Deg: continue
    n+=1
    for k,v in R['checks'].items():
        if not v: fails[k]=fails.get(k,0)+1
    mins['H2']=min(mins['H2'],R['H2_margin']); mins['H3']=min(mins['H3'],R['H3_margin']); mins['H3x']=min(mins['H3x'],R['H3x_margin'])
print('evaluated',n,'failures',fails,'min margins',mins)
print('screws fresh:')
for V in (14,18,24):
    G=screw(V,V//2-1,V//2-2,M=10**7,eps=100)
    R=evaluate(G)
    print(V,{k:R[k] for k in ('x','x2','xs','x2s','sigma','b','sumbeta','mpar','mpar_s','J1','J0.5','J0.25')},R['allok'])
