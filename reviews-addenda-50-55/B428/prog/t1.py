# Lemma Q tests, SNS test, table arithmetic, degree tests -- all integer/Fraction except where noted
import itertools, random, math
from fractions import Fraction as Fr
from itertools import combinations, permutations
import numpy as np
def det(M):
    M=[r[:] for r in M]; n=len(M); s=1; p=1
    for i in range(n):
        q=next((r for r in range(i,n) if M[r][i]!=0),None)
        if q is None: return 0
        if q!=i: M[i],M[q]=M[q],M[i]; s=-s
        for r in range(i+1,n):
            for c in range(i+1,n): M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//p
        p=M[i][i]
    return s*M[-1][-1]
print("== Lemma Q: paraboloid grids u_x(v_y)=|x-y|^2, D-dim, rank D+2")
for D,mx in((1,30),(2,8),(3,5)):
    for g in range(2,mx):
        R=D*(g-1)**2; r=D+2; m=g**D
        assert m<=math.ceil(2*r*R)**r and m<=(r*R+1)**r
print("ok; D=2 gives r=4, m=g^2, R=2(g-1)^2 < 2m : one row allows R of order m")
# random integer systems r=2..4: greedily build, compare bounds
random.seed(1); worst=0
for r in (2,3,4):
  for _ in range(4000):
    us=[];vs=[]
    for _ in range(60):
        u=[random.randint(-3,3) for _ in range(r)]; v=[random.randint(-3,3) for _ in range(r)]
        d=lambda a,b:sum(x*y for x,y in zip(a,b))
        if d(u,v)==0 and all(d(u,y)>0 for y in vs) and all(d(x,v)>0 for x in us): us.append(u);vs.append(v)
    if len(us)>=2:
        vals=[d(us[i],vs[j]) for i in range(len(us)) for j in range(len(us)) if i!=j]
        R=Fr(max(vals),min(vals)); m=len(us)
        assert m<=math.ceil(2*r*R)**r and m<=(math.floor(r*R)+1)**r
        worst=max(worst,m)
print("random systems ok, largest m",worst)
print("cover of [-1,1] by ceil(2/s) half-open intervals, s=1/2: end", -1+Fr(1,2)*4,"-> point 1 not covered")
print("== 6x6 zero/plus patterns with >=3 pluses in every row: sign-nonsingular?")
rows=[tuple(1 if i in c else 0 for i in range(6)) for c in combinations(range(6),3)]
perms=list(permutations(range(6)))
def per(M):
    dp={0:1}
    for r in M:
        nd={}
        for S,v in dp.items():
            for c in range(6):
                if r[c] and not S>>c&1: nd[S|1<<c]=nd.get(S|1<<c,0)+v
        dp=nd
    return dp.get(63,0)
cnt=0;z=0
for C in combinations(rows,6):
    p=per(C)
    if p==0: z+=1; continue
    if abs(det([list(r) for r in C]))==p: cnt+=1; ex=C
print("exactly-3 matrices with distinct rows:",math.comb(20,6),"per=0:",z,"SNS:",cnt, ex if cnt else "")
print("== growth table endpoints")
for nm,N1,f1,N2,f2 in [("hubs",24,22,103,189),("M3 tw",25,21,100,175),("M3 arcs",20,16,99,174),("hub milp",24,37,103,252),("greedy",20,28,168,327)]:
    print(nm,round(f1/N1**1.5,3),round(f2/N2**1.5,3),"exp",round(math.log(f2/f1)/math.log(N2/N1),3))
print("3 orbits at 51: ",99/51**1.5)
