# real grids must satisfy every ungated clause (relations, no crossing) and every circle rule instance of v3; Pak's free grid must break circle rules only
import sys,json,itertools as I,random; sys.argv=['x','nohom','nocircle']
import builtins,re
src=open('v3.py').read(); a,b=src.split("main=Solver("); a=a.replace("timeout","")
ns={}; exec(a,ns); chi,base,pts,ix,M,places,norm=[ns[k] for k in('chi','base','pts','ix','M','places','norm')]; par=ns['par']; num=ns['num']
rules=json.load(open('rules3.json'))
def det(m):
    a,b,c,d=m
    s=0
    for p in I.permutations(range(4)):
        sg=1
        for i in range(4):
            for j in range(i): sg*= -1 if p[j]>p[i] else 1
        s+=sg*a[p[0]]*b[p[1]]*c[p[2]]*d[p[3]]
    return s
def check(name,ray,d1,d2,j0=0,k0=0):
    pos=lambda u:u[0]*d1+u[1]*d2
    R=[]
    for g,u in pts:
        R.append(ray(g,(j0+pos(u)) if g=='b' else (k0+pos(u)) if g=='c' else (j0-k0+pos(u))))
    val={}; zero=0
    for q in I.combinations(range(17),4):
        z=det([R[i] for i in q]); zero+=z==0; val[num[q]]=z>0
    t=lambda l: val[abs(l)]==(l>0)
    bad=sum(not any(t(l) for l in c) for c in base); br=0; tot=0
    for sh,core in rules:
        sh=tuple(tuple(x) for x in sh)
        for Q in places[sh]:
            l=[(1 if b else -1)*chi(*[Q[i] for i in f]) for f,b in core]
            tot+=1; s=sum(t(x) for x in l); br+= s in (0,len(l))
    print(name,'zero dets',zero,'| broken relations/no-crossing clauses',bad,'of',len(base),'| circle rules that fire',br,'of',tot,flush=True)
def fromfile(fn,p,m):
    s=json.load(open(fn)); mem=[tuple(t) for t in s['members']]; R=s['rays4']; N=s.get('corner_names')
    return s,mem,R,N
