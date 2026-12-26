import itertools
from fractions import Fraction as R
from part2 import rref
rank=lambda vs: len(rref([list(map(R,v)) for v in vs])[1])
s=[1,2,1,1,4,R(1,3)];t=[R(1,2),1,1,3,2,1];u=[R(a)/b for a,b in zip(s,t)]
a=[1,0,1,1,0,0];b=[1,1,0,0,1,0];c=[0,1,1,0,0,1]
ap=lambda D,v,n=1:[R(d)**n*x for d,x in zip(D,v)]
print('rank6 stabilisers',[rank([v,ap(D,v)])==1 for v,D in((a,s),(c,t),(b,u))])
for v,D in((a,t),(b,s),(c,s)): 
    o=[ap(D,v,n) for n in range(-4,5)]; print(' no 3 collinear',all(rank(x)==3 for x in itertools.combinations(o,3)))
p=2
def mv(M,v): return tuple(sum(x*y for x,y in zip(r,v))%p for r in M)
def mm(A,B): return tuple(tuple(sum(x*y for x,y in zip(r,c))%p for c in zip(*B)) for r in A)
def clen(M,v):
    n=0
    while any(v): n+=1; v=mv(M,v)
    return n
for d in (1,2,3,4):
    pos=[(i,j) for i in range(d) for j in range(i+1,d)]; ups=[]
    for bits in itertools.product(range(p),repeat=len(pos)):
        A=[[0]*d for _ in range(d)]
        for (i,j),x in zip(pos,bits): A[i][j]=x
        ups.append(tuple(map(tuple,A)))
    V=list(itertools.product(range(p),repeat=d)); m2=m3=-9;cnt=0
    for N in ups:
        for M in ups:
            if mm(N,M)!=mm(M,N): continue
            cnt+=1; z=(0,)*d; la=lb=lc=0
            for v in V:
                x,y=mv(N,v),mv(M,v)
                if x==z: la=max(la,clen(M,v))
                if y==z: lc=max(lc,clen(N,v))
                if x==y: lb=max(lb,clen(N,v))
            m2=max(m2,la+lc-d,la+lb-d,lb+lc-d); m3=max(m3,la+lb+lc-d)
    print('F2 d',d,'pairs',cnt,'max excess two lines',m2,'three lines',m3)
