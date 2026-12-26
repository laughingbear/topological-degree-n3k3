# 5-space family P961 (III), own check. a_x,b_y,c_z in R^6, f_ij. Hubs c_z span a 3-space W; v=c-plane point -> hubs on a line.
from itertools import permutations, combinations
from fractions import Fraction as F
import sympy as sp
a=lambda x:(x*x,-2*x,0,1,0,0); b=lambda y:(y*y,0,-2*y,0,1,0); c=lambda z:(z*z,2*z,2*z,1,1,2)
f=lambda i,j:(1,i,j,i*i,j*j,i*j); dot=lambda u,w:sum(p*q for p,q in zip(u,w))
n=60; X=(30,32,34); Y=(30,36,42)
s=[x+y for x in X for y in Y]; assert len(set(s))==9
st=sorted(s); gaps=[(-1,st[0])]+list(zip(st,st[1:]))+[(st[-1],2*n)]
H={('a',x):set(range(x,x+n)) for x in X}; H.update({('b',y):set(range(y,y+n)) for y in Y})
print("times (=x+y)",st); print("every one of the six corners has a hub in every gap:",all(any(lo<h<hi for h in hs) for lo,hi in gaps for hs in H.values()))
# exact signs of f_ij on everything: >=0, zero only at own corners
for i in X:
  for j in Y:
    assert all((dot(f(i,j),a(x))==0)==(x==i) and dot(f(i,j),a(x))>=0 for x in range(n))
    assert all((dot(f(i,j),b(y))==0)==(y==j) and dot(f(i,j),b(y))>=0 for y in range(n))
    assert all((dot(f(i,j),c(-z))==0)==(z==i+j) and dot(f(i,j),c(-z))>=0 for z in range(2*n-1))
btw=lambda x,p,q:p<x<q or q<x<p
cn=Counter=dict(N=0,step4=0,neither=0)
for sg in(1,-1):
 for px in permutations(X):
  for py in permutations(Y):
    T=lambda i,j:sg*(px[i]+py[j])
    R=[(i,k,j,l) for i,k in combinations(range(3),2) for j,l in combinations(range(3),2)]
    N=all(btw(T(i,j),T(k,j),T(i,l)) for i,k,j,l in R); S=all(not btw(T(k,l),T(k,j),T(i,l)) for i,k,j,l in R)
    cn['N']+=not N; cn['step4']+=N and not S; cn['neither']+=N and S
print("72 labellings of the table: Lemma N violated",cn['N'],"| N holds but step 4 violated",cn['step4'],"| none violated",cn['neither'])
# v on an edge of the polygon conv{c_z}: v=c_0+s*c_-1 (step 0 of the claim) ; hubs on a line ; directions in R^6/W = R^3
v=[p+F(7,5)*q for p,q in zip(c(0),c(-1))]
W=sp.Matrix([c(0),c(-1),c(-2)]); assert W.rank()==3
dets=[sp.Matrix([c(0),c(-1),c(-2),a(x),a(x2),b(y)]).det() for x,x2 in combinations(X,2) for y in Y]
dets+=[sp.Matrix([c(0),c(-1),c(-2),a(x),b(y),b(y2)]).det() for y,y2 in combinations(Y,2) for x in X]
print("det(W; three corner directions), all 18 triples p,p',q and p,q,q': nonzero:",all(d!=0 for d in dets),sorted(set(map(int,dets))))
print("=> no corner is 'between' two others: Phi does not exist (first false line: R^5/(hub plane)=R^3)")
# mixed triples of all corners used by the proof: is any direction a positive combination of two others anywhere?
P=[('a',x) for x in range(12)]+[('b',y) for y in range(12)]
vec=lambda k:(k[1],0,1,0) 
u=lambda k:sp.Matrix(a(k[1]) if k[0]=='a' else b(k[1]))
print("rank of all a-directions + b-directions mod W:",sp.Matrix([c(0),c(-1),c(-2)]+[a(x) for x in range(5)]+[b(y) for y in range(5)]).rank()-3)
# Table P945: hubs off the line
t=[[11,9,13,2],[3,6,10,16],[1,14,4,7],[5,15,8,12]]
hub=[(F(1,k)-t[j-1][k-1],F(-3,4)-j*t[j-1][k-1],1,t[j-1][k-1]) for j in range(1,5) for k in range(1,5)]
print("P945 table: rank of the 16 hubs (2 = on one line):",sp.Matrix(hub).rank())
bad=0;tot=0
for r in combinations(range(4),3):
  for q in combinations(range(4),3):
    rr=r[::-1];qq=q[::-1]; T=lambda i,j:t[rr[i]][qq[j]]; tot+=1   # index 1 = far = outermost
    R=[(i,k,j,l) for i,k in combinations(range(3),2) for j,l in combinations(range(3),2)]
    bad+=not all(btw(T(i,j),T(k,j),T(i,l)) and not btw(T(k,l),T(k,j),T(i,l)) for i,k,j,l in R)
print("P945: 3x3 subtables violating N or step 4:",bad,"of",tot,"(allowed there: hubs not on a line)")
# 5x5 grids of P944 section 6 (time j-k) and Pak (k-j), near to far: orders only
for nm,g in(("grid j-k",lambda j,k:j-k),("Pak k-j",lambda j,k:k-j)):
    far=lambda i:5-i
    e4=0;nn=0;tt=0
    for i,k in combinations(range(5),2):
      for j,l in combinations(range(5),2):
        T=lambda x,y:g(far(x),far(y)); e,A,B,O=T(i,j),T(k,j),T(i,l),T(k,l); tt+=1
        nn+=btw(e,A,B); e4+= O!=e and btw(O,A,B)
    print(nm,": 2x2 subtables",tt,"Lemma N holds",nn,"O strictly between A and B, O != e (so circles must occur):",e4)
