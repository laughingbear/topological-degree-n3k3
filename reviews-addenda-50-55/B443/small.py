import random, math
from fractions import Fraction as F
from itertools import combinations, product
random.seed(7)
# --- class probability in P4
def pr(V,j):
    p=2.0**-j; return (math.comb(V,3)-(3*V-6)*(V-2))*p**3*(1-p)**(V-3)
print("min prob",min((pr(V,j),V,j) for j in range(6,13) for V in range(2**j,2**(j+1))), "V=8..63 bracket ok",all(V*V/2-3.5*V+6>=V*V/8 for V in range(8,500)))
# exact solver 4x4
def solve(M,b):
    n=len(M);A=[[F(x) for x in r]+[F(y)] for r,y in zip(M,b)]
    for i in range(n):
        p=next((r for r in range(i,n) if A[r][i]!=0),None)
        if p is None: return None
        A[i],A[p]=A[p],A[i]; q=A[i][i]; A[i]=[x/q for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]!=0:
                m=A[r][i]; A[r]=[x-m*y for x,y in zip(A[r],A[i])]
    return [r[-1] for r in A]
def coef(basis,x): return solve([[b[i] for b in basis] for i in range(4)],x)
def cross(s,t):
    # do triangles s,t (lists of 3 rays) meet in a point using an unshared corner? shared corners removed; exact.
    sh=[p for p in s if p in t]; a=[p for p in s if p not in sh]; b=[p for p in t if p not in sh]
    # relation sum(+a) - sum(+b) + sum(real sh)=0 with nonneg a,b nontrivial ... sh coefficient free = x-z
    vs=[(p,1) for p in a]+[(p,-1) for p in b]+[(p,0) for p in sh]
    # minimal dependent sets have <=5 vectors in R^4
    for k in range(2,6):
        for S in combinations(range(len(vs)),k):
            # kernel one dimensional: fix last coefficient
            M=[[vs[i][0][r] for i in S] for r in range(4)]
            if k<5: continue
            sol=solve([row[:4] for row in M],[-row[4] for row in M])
            if sol is None: continue
            c=sol+[F(1)]
            for sg in (1,-1):
                ok=True;non=False
                for i,ci in zip(S,c):
                    o=vs[i][1]; val=ci*sg
                    if o==0: continue
                    if val*o<0: ok=False;break
                    if val!=0: non=True
                if ok and non: return True
    return False
rp=lambda: tuple([F(random.randint(-999,999)) for _ in range(3)]+[F(1)])
# --- Lemma S
hit=0;fail=0;n=0
while hit<3000:
    a,a2,b,b2,c1,c2=[rp() for _ in range(6)]; n+=1
    s1=coef((a,a2,b,b2),c1); s2=coef((a,a2,b,b2),c2)
    if s1 is None or any((x>0)!=(y>0) for x,y in zip(s1,s2)): continue
    sg=[x>0 for x in s1]
    if sg not in ([True,False,True,False],[False,True,False,True]): continue
    hit+=1
    if not cross([a,b,c1],[a2,b2,c2]): fail+=1
print("Lemma S: same side + crossing seen from c1:",hit,"fail",fail)
# --- Lemma 2 at random and at the ends of the ranges
e=[tuple(F(int(i==j)) for i in range(4)) for j in range(3)]
fail=0
for _ in range(3000):
    w=F(random.randint(1,100),100); r=w/8
    u=lambda m: m*random.choice([F(-1),F(1),F(random.randint(-100,100),100)])
    k=w/8*random.choice([F(1),F(random.randint(1,1000),1000),F(1,10**6)]); l=w/8*random.choice([F(1),F(random.randint(1,1000),1000),F(1,10**6)])
    a=(F(1),u(k/w),u(k/w),k); b=(u(l/w),F(1),u(l/w),-l); c=(u(r),u(r),F(1),u(r))
    Z=4/w;X=F(1);Y=1+Z*c[3]
    p=[l*X*x+k*Y*y+k*l*Z*z for x,y,z in zip(a,b,c)]
    if not(p[3]==0 and min(p[:3])>0 and Y>0): fail+=1
print("Lemma 2: 3000, fail",fail)
# --- Prop E, exact, s=4
s=4;pts=[];h=[]
T=[F(i) for i in range(-4,4)]
for t in T: pts.append((t,t*t,t**3,F(1)));h.append(t**4)
mem=[]
fn={}
for i in range(s):
    for j in range(s):
        p,q=T[i],T[s+j]   # x^4-(x-p)^2(x-q)^2 = affine in (x,x^2,x^3)
        S=p+q;R=p*q       # (x^2-Sx+R)^2=x^4-2Sx^3+(S^2+2R)x^2-2SRx+R^2
        fn[i,j]=(2*S*R,-(S*S+2*R),2*S,-R*R)
for (i,j),f in fn.items():
    m=[(x+y)/2+F(random.randint(-9,9),10**6) for x,y in zip(pts[i][:3],pts[s+j][:3])]+[F(1)]
    pts.append(tuple(m)); h.append(sum(x*y for x,y in zip(f,m))); mem.append((i,s+j,len(pts)-1,f))
bad=0
for i,j,c,f in mem:
    for q in range(len(pts)):
        v=sum(x*y for x,y in zip(f,pts[q]))
        if (q in (i,j,c) and v!=h[q]) or (q not in (i,j,c) and v>=h[q]): bad+=1
print("Prop E s=4: members",len(mem),"violations",bad)
# --- Pak's grid: every full M x M grid is free (even sublattice j=2j',k=2k'), theorem G "value 1"
def pak(M,sh=1):
    m=2*M; q=4*(sh+m)
    B={j:(F(1),F(-(sh+j)),F(0),F(q)**(2*j-1)) for j in range(1,m+1)}
    C={k:(F(1),F(sh+k),F(q)**(2*k),F(0)) for k in range(1,m+1)}
    A={i:(F(0),F(0),F(1),F(q)**(2*i)) for i in range(-m,m+1)}
    return [(A[2*(j-k)],B[2*j],C[2*k]) for j in range(1,M+1) for k in range(1,M+1)]
for M in (3,4,5):
    g=pak(M); print("Pak sublattice grid",M,"crossing pairs",sum(cross(list(s),list(t)) for s,t in combinations(g,2)))
