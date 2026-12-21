import sys,random,json,math,glob; sys.path.insert(0,'/home/claude/review88/rev')
from core import *; from q88 import *
rng=random.Random(6)
def screw(V,r,s,M=10**9,eps=10**3):
    out=[]
    for j in range(1,V+1):
        a,b=2*math.pi*r*j/V,2*math.pi*s*j/V
        out.append(tuple(int(round(M*c))+rng.randint(-eps,eps) for c in (math.cos(a),math.sin(a),math.cos(b),math.sin(b))))
    return out
def moment(V,M=10**9):
    return [tuple(int(round(M*c)) for c in (math.cos(-2*math.pi*j/V),math.sin(-2*math.pi*j/V),math.cos(-4*math.pi*j/V),math.sin(-4*math.pi*j/V))) for j in range(1,V+1)]
for V in range(8,32,2):
    G=screw(V,V//2-1,V//2-2)
    S=[neg(p) if j%2 else p for j,p in zip(range(1,V+1),G)]   # s_j=(-1)^j, label j
    Mo=moment(V)
    close=max(abs(a-b) for p,q in zip(S,Mo) for a,b in zip(p,q))
    try:
        A,B,_=AB(G); As,Bs,_=AB(S)
        print(V, 'x',xx(G),'rs',(V//2-1)*(V//2-2),'x*',xx(S),'x2',x2(G),'x2*',x2(S),'maxA*',max(As),'maxB',max(B),'b',sum(B)/2,
              'lam',x2(G)-x2(S),'|S-moment|_inf/1e9',close/1e9, flush=True)
    except Deg as d: print(V,'deg',d)
# orientation convention check on data: flipping odd vs even labels gives A-related polygons with equal numbers
diff=0
for f in sorted(glob.glob('/home/claude/review88/data/*.json')):
    G=[tuple(p) for p in json.load(open(f))['G']]; S1=flip_odd(G); S2=A_(S1)
    if (xx(S1),x2(S1),AB(S1)[0])!=(xx(S2),x2(S2),AB(S2)[0]): diff+=1
print('data: flip-odd vs flip-even disagreements:',diff)
