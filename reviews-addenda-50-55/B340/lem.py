from chk import *
import sympy as sp
b,b2,c,c2,P,R=sp.symbols('b b2 c c2 P R')
B=[1,-P,0,b];B2=[1,-P-1,0,b2];C=[1,R,c,0];C2=[1,R+1,c2,0];I=[[int(i==j) for j in range(4)] for i in range(4)]
print([sp.factor(sp.Matrix([v,B,B2,C]).det()) for v in I]); print([sp.factor(sp.Matrix([v,C,C2,B]).det()) for v in I])
print(sp.expand(sp.Matrix([B,B2,C,C2]).det()-(-b*(c2-c)+(b2-b)*((P+R)*(c2-c)-c))))
for m in range(3,8):
  for M in(1,2):
    q=4*(M+m); X=lambda e:q**(e+4*m)  # common factor q^(4m), for A only
    Bf=lambda j:[q,-(M+j)*q,0,q**(2*j)]; Cf=lambda k:[1,M+k,q**(2*k),0]; Af=lambda i:[0,0,X(0),X(2*i)]
    s=lambda *v:(lambda d:(d>0)-(d<0))(det([list(x) for x in v]))
    for i in range(-m,m+1):
      for j in range(1,m):
        for k in range(1,m+1):
          assert s(Af(i),Bf(j),Bf(j+1),Cf(k))==s(Cf(k-1) if j-k<=i-1 else Cf(k+1),Bf(j),Bf(j+1),Cf(k))!=0
          assert s(Cf(k-1),Bf(j),Bf(j+1),Cf(k))==1
          assert s(Af(i),Cf(j),Cf(j+1),Bf(k))==s(Bf(k+1) if k-j<=i+1 else Bf(k-1),Cf(j),Cf(j+1),Bf(k))!=0
          assert s(Bf(k-1),Cf(j),Cf(j+1),Bf(k))==1
print('Lemma 1 ok')
# Lemma 4: exact list of triangles t of G with B1+C1 in cone(t)+Rp (Cramer in R^4 with columns t,p)
for rule in(2,3):
  for m in range(3,10):
    co,S,st,free,near,G,K=build(m,rule,set() if rule==3 else None)
    u=[a+b for a,b in zip(co['B',1],co['C',1])]; p=[-x for x in co['o',0]]; hit=[]
    for t in G:
        v=[co[x] for x in t]; d=det(v+[p]); lam=[det(v[:r]+[u]+v[r+1:]+[p])*(1 if d>0 else -1) for r in range(3)]
        if min(lam)>=0: hit.append(t)
    assert sorted(hit)==[(('B',1),('B',2),('C',1)),(('B',1),('C',1),('C',2))],hit
print('Lemma 4 ok')
for m in(11,12): 
    r=check(m,2,full=False); print(m,len(r[2]),len(r[3]),len(r[4]),len(r[1]),flush=True)
for m in(12,13):
    r=check(m,3,rng=random.Random(m),full=False); print('T2',m,len(r[2]),len(r[5]),flush=True)
