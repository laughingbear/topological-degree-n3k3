import sys,pickle,random,math
from viewlib import *
m=int(sys.argv[1]);tl=float(sys.argv[2])
m0,M,c,Z,B,_=pickle.load(open(f'tri_{m}_1_0.pkl','rb'));ray=fixed_rays(m,M);q=4*(M+m)
T=[(('A',a-b),('B',a),('C',b)) for a,b in Z];n=len(Z);rng=random.Random(7);t0=time.time()
def count(v):
    bf=[[i!=j and before(T[i],T[j],v,ray) for j in range(n)] for i in range(n)]
    return sum((bf[u[0]][u[1]] and bf[u[1]][u[2]] and bf[u[2]][u[0]]) or (bf[u[1]][u[0]] and bf[u[2]][u[1]] and bf[u[0]][u[2]]) for u in B)
# simple candidates v = (e0, s, +-q^a, +-q^b) : e0 in {0,1}
best=(0,None);C=[(w,s,sx*q**a,sz*q**b) for w in(0,1) for s in(-1,0,1,2) for a in range(1,2*m+2) for b in range(0,2*m+1) for sx in(1,-1) for sz in(1,-1)]
rng.shuffle(C);k=0
for v in C:
    if time.time()-t0>tl:break
    # strictness: test v and three nearby scalings would be needed for shared-corner cases; count is of closed relations
    x=count(v);k+=1
    if x>best[0]:
        best=(x,v);a=round(math.log(abs(v[2]),q));b=round(math.log(abs(v[3]),q));print('m',m,'q',q,'seen',x,'of',len(B),'v=(%d,%d,%sq^%d,%sq^%d)'%(v[0],v[1],'-' if v[2]<0 else '',a,'-' if v[3]<0 else '',b),flush=True)
print('tried',k)
