# extra: exact tests of Lemma 1, 2, side sizes for large ranges; members in rule 3
from rk import *
n=0
for m in range(3,8):
  for M in (1,3,11):
    q=4*(M+m); B=lambda j:(1,-(M+j),0,Fraction(q)**(2*j-1)); C=lambda k:(1,M+k,Fraction(q)**(2*k),0); A=lambda i:(0,0,1,Fraction(q)**(2*i))
    def d3(v,a,b,c):
        r=[[Fraction(x) for x in y] for y in (v,a,b,c)];s=1
        for i in range(4):
            p=next((k for k in range(i,4) if r[k][i]),None)
            if p is None:return 0
            if p!=i:r[i],r[p]=r[p],r[i];s=-s
            for k in range(i+1,4):
                f=r[k][i]/r[i][i]; r[k]=[x-f*y for x,y in zip(r[k],r[i])]
        for i in range(4): s*=sg(r[i][i])
        return s
    for j in range(1,m+1):
      for k in range(1,m+1):
        for i in range(-m-2,m+3):
          d=j-k
          if j<m:
            t=(B(j),B(j+1),C(k)); assert d3(A(i),*t)==d3(C(k-1) if d<=i-1 else C(k+1),*t)!=0; n+=1
          if k<m:
            t=(C(k),C(k+1),B(j)); assert d3(A(i),*t)==d3(B(j+1) if d<=i+1 else B(j-1),*t)!=0; n+=1
print('Lemma 1 cases',n)
# rule 3, quarter of the free switches up: members still quadratic (non-polytopal families)
random.seed(1)
for m in (8,11,14,17):
  F=[(j,k) for j in range(2,m-1) for k in range(2,m-1) if (j-k)%3==2]
  up=set(random.sample(F,len(F)//10)); ch={x:int(x in up) for x in F}
  L,S,K,G=build(m,1,3,ch)
  tri={f for t in K for f in itertools.combinations(t,3)}
  mem=[(j,k) for j in range(1,m+1) for k in range(1,m+1) if (j-k)%3==0 and (('A',j-k),('B',j),('C',k)) in tri]
  V={v for t in K for v in t}
  print(m,len(V),'free',len(F),'up',len(up),'members',len(mem),'of',sum((j-k)%3==0 for j in range(m) for k in range(m)))
