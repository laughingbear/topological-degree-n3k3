# Lemma 0 on cut maps for K(2),K(3); then a search: rank 3 system of K(2) NOT in a half-space (common line through the inside)
import sys,random,math,time
sys.argv=['x']; exec(open('rA.py').read())
random.seed(1);N,K0,K,tk=build(3);X=Cx(K);V=X.V;n=len(V);best=None;t0=time.time();tot=0
def score(vec):
    try:S=split3(vec,V)
    except AssertionError:return None
    if len(S)!=n*(n-1)+2:return None   # in a half-space
    return sum(not X.good(W) for W in S)
def start():
    d={}
    for v in V:
        t={'a':10-3*v[1],'c':120+3*v[1],'b':250-3*v[1],'o':262}[v[0]]+random.random()
        d[v]=(round(1e4*math.cos(math.radians(t))),round(1e4*math.sin(math.radians(t))),random.randint(-3000,3000))
    return d
while time.time()-t0<480:
    d=start();s=score(d);
    if s is None:continue
    tot+=1;fail=0
    while fail<250 and s and time.time()-t0<480:
        e=dict(d);v=random.choice(V);h=random.choice([30,300,3000]);e[v]=tuple(x+random.randint(-h,h) for x in d[v]);r=score(e)
        if r is not None and r<=s: fail=0 if r<s else fail+1; d,s=e,r
        else: fail+=1
    if best is None or s<best[0]: best=(s,d);print('bad splits',s,'of',n*(n-1)+2,'start',tot,flush=True)
    if s==0: print(d);break
T=[frozenset([('a',i),('b',j),('c',(i+j)//4)]) for i in range(1,7) for j in range(1,7) if (i+j)%4==0]
if best[0]==0: S=split3(best[1],V);print('most members cut:',max(sum(0<len(t&W)<3 for t in T) for W in S),'of',len(T))
