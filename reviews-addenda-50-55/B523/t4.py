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
    nc+=1; ctrl+= not(cross(('a','b','c'),('A','B','C'),P) or cross(('a','b','C'),('A','B','c'),P))
print("Lemma S cases",n,"fail",badL,"control (other class) no crossing in",ctrl,"of",nc,flush=True)
# Lemma 2, extreme corners of the box, exact point formula
bad=0;n=0;ctl=0
def L2(w,k,l,a2,a3,b1,b3,c1,c2,c4):
  Z=Fr(4)/w;Y=1+Z*c4
  p=(l+k*Y*b1+k*l*Z*c1, l*a2+k*Y+k*l*Z*c2, l*a3+k*Y*b3+k*l*Z, l*k-k*Y*l+k*l*Z*c4)
  return Y>0 and p[0]>0 and p[1]>0 and p[2]>0 and p[3]==0
for _ in range(300):
  w=Fr(random.randint(1,50),50); k=w/8*Fr(random.randint(1,20),20); l=w/8*Fr(random.randint(1,20),20); r=w/8
  for e in itertools.product((-1,1),repeat=7):
    n+=1; bad+= not L2(w,k,l,e[0]*k/w,e[1]*k/w,e[2]*l/w,e[3]*l/w,e[4]*r,e[5]*r,e[6]*r)
    ctl+= not L2(w,k,l,e[0]*k/w,e[1]*5*k/w,e[2]*l/w,e[3]*l/w,e[4]*r,e[5]*r,e[6]*r)
print("Lemma 2 corners",n,"fail",bad,"control (a3 five times too large)",ctl,flush=True)
# Prop E
for s in (2,3):
  for eps in (Fr(1,10**6),Fr(3)):
    T=random.sample(range(-8,9),2*s); A,B=T[:s],T[s:]
    ok=True; pts={}; h={}; Y={}
    for i,t in enumerate(T): pts[i]=(1,t,t*t,t**3); h[i]=Fr(t)**4
    fam=[]
    for i in range(s):
      for j in range(s,2*s):
        x,y=T[i],T[j]
        # t^4-(t-x)^2(t-y)^2 ; (t^2 - S t + Q)^2 = t^4 -2S t^3 +(S^2+2Q)t^2 -2SQ t+Q^2
        S,Q=x+y,x*y; Y[i,j]=(-Q*Q,2*S*Q,-(S*S+2*Q),2*S)
        m=[Fr(u+v)/2 for u,v in zip(pts[i],pts[j])]
        c=(1,)+tuple(z+eps*random.randint(1,9) for z in m[1:]); pts['c',i,j]=c
        h['c',i,j]=sum(a*b for a,b in zip(Y[i,j],c)); fam.append((i,j,('c',i,j)))
    v=0
    for t in fam:
      for p in pts:
        val=sum(a*b for a,b in zip(Y[t[0],t[1]],pts[p]))
        if (p in t and val!=h[p]) or (p not in t and not val<h[p]): v+=1
    print("Prop E s",s,"offset",eps,"violations",v)
