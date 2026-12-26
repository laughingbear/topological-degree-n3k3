import re,itertools,random
from math import comb
from fractions import Fraction as Fr
from cd import gauss,coherent,fvec,deg,swap
random.seed(77)
tex=open('NOTE.tex').read();blk=tex[tex.index('{rrrrrrrrrrr}')+13:];blk=blk[:blk.index('\\end{array}')]
blk=blk.replace('\\\\[2pt]\\hline\\rule{0pt}{8pt}','\\\\')
rows=[[int(z) for z in r.strip().split('&')] for r in blk.split('\\\\') if r.strip()]
assert len(rows)==10 and all(len(r)==11 for r in rows)
a=[[rows[i][j] for i in range(5)] for j in range(11)];C={j:[rows[i+5][j] for i in range(5)] for j in range(11)}
m6=[gauss([[1]+a[j] for j in t],[1]*6)[0] for t in itertools.combinations(range(11),6)]
m5=[gauss([C[j] for j in t],[1]*5)[0] for t in itertools.combinations(range(11),5)]
print('minors',len(m6),sum(x!=0 for x in m6),min(map(abs,m6)),len(m5),sum(x!=0 for x in m5),min(map(abs,m5)))
K=[]
for t in itertools.combinations(range(11),5):
    s={gauss([[1]+a[j] for j in t+(x,)],[1]*6)[0]>0 for x in range(11) if x not in t}
    if len(s)==1: K.append(t if s.pop() else swap(t))
f=fvec(K);print('facets',len(K),'f-vector',f,'coherent',coherent(K),'Dehn-Sommerville',f[4]==2*f[1]-6*f[0]+12,f[2]==2*f[4]+2*f[0]-4)
print('degree,p',[deg(K,C,[random.randint(-10**6,10**6) for _ in range(5)]) for _ in range(12)],'(A1)',Fr(f[4],2)-Fr(f[2],12))
def M(d,N): return 2 if d==1 else (Fr(N,N-d//2)*comb(N-d//2,d//2) if d%2==0 else 2*comb(N-(d+1)//2,(d-1)//2))
import math
for N in range(7,13):
    k=N-6;b=Fr(min(M(5,N),M(k,N)),2);print(N,'k',k,'B2 max',math.ceil(b)-1,'half M(5,N)',M(5,N)/2,'ThmB',(5*N*N-40*N+76)//16)
