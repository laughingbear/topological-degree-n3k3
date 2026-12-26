import random, itertools
from fractions import Fraction as Fr
from t3h import cross, common
random.seed(3)
def det(M):
  M=[list(map(Fr,r)) for r in M]; n=len(M); s=Fr(1)
  for i in range(n):
    p=next((r for r in range(i,n) if M[r][i]!=0),None)
    if p is None: return Fr(0)
    if p!=i: M[i],M[p]=M[p],M[i]; s=-s
    s*=M[i][i]
    for r in range(i+1,n):
      f=M[r][i]/M[i][i]
      M[r]=[x-f*y for x,y in zip(M[r],M[i])]
  return s
sg=lambda x:(x>0)-(x<0)
rp=lambda B=6:(1,)+tuple(random.randint(-B,B) for _ in range(3))
def signs(c,b): # signs of coordinates of c in basis b
  D=det(b); return tuple(sg(det(b[:i]+[c]+b[i+1:])*D) for i in range(4))
n=0;badL=0;ctrl=0;nc=0
while n<250 or nc<250:
  a,a2,b,b2=[rp() for _ in range(4)]
  if det([a,a2,b,b2])==0: continue
  c1,c2=rp(),rp(); B=[a,a2,b,b2]; s1=signs(c1,B); s2=signs(c2,B)
  if s1 not in((1,-1,1,-1),(-1,1,-1,1)): continue
  P=dict(a=a,A=a2,b=b,B=b2,c=c1,C=c2)
  if det([a,b,c1,(1,0,0,99991)])==0: pass
  if s1==s2 and n<250:
    n+=1; badL+= not cross(('a','b','c'),('A','B','C'),P)
  if s1!=s2 and nc<250:
    nc+=1; ctrl+= not cross(("a","b","c"),("A","B","C"),P)
print("Lemma S cases",n,"fail",badL,"control (other class) no crossing in",ctrl,"of",nc,flush=True)
# window inequality control: name-dependent property "only hubs |i|>=2" ; point-count property N<=pts^2/20 (not closed under deleting points)
g=lambda m:sum(abs(j-k)>=2 for j in range(m) for k in range(m))
c=lambda a,b:-(-a//b)
print("control hubs>=2: violations",sum(g(m)>c(m,M)**2*g(M) for m in range(1,21) for M in range(1,21)))
f=lambda m:min(m*m,(4*m-1)**2//20)
print("control N<=pts^2/20 : share at m=50,500",f(50)/2500,f(500)/250000,"(neither 1 nor ->0)")
