# B444 own encoding. Points: names; variables = signs of sorted 4-sets, glued with sign.
import itertools as it, re, sys, time
from pysat.solvers import Solver
def par(seq):
    return -1 if sum(seq[i]>seq[j] for i in range(len(seq)) for j in range(i))%2==0 and False else (1 if sum(seq[j]>seq[i] for i in range(len(seq)) for j in range(i))%2==0 else -1)
# ---- rule table straight from the text
def table(fn="PROOFS-ramsey.md"):
    R=[]
    for l in open(fn):
        m=re.match(r"\| ([PQ]\d) \|(.*)\|(.*)\|(.*)\|",l)
        if m:
            f=lambda s:[tuple(x.split()) for x in re.findall(r"\[([^\]]*)\]",s)]
            R.append((m[1],f(m[2]),f(m[3])))
    return R
RP=['x','y','z','u','u*','v','v*']; RQ=['x','p','p*','q','q*','r','r*','r**']
TP=[('x','y','z'),('x','u','u*'),('y','v','v*')]; TQ=[('x','p','p*'),('x','q','q*'),('r','r*','r**')]
# ---- rank 5 local problem: n lifted corners 0..n-1 and e=n; variables = signs of 5-sets
def rank5(names,tris,pos,neg,extra=()):
    n=len(names); ix={a:i for i,a in enumerate(names)}
    V={s:i+1 for i,s in enumerate(it.combinations(range(n+1),5))}
    def L(*s): return par(s)*V[tuple(sorted(s))]
    cl=[]
    for tr in it.combinations(range(n+1),3):          # quotient by 3 points = plane
        rest=[i for i in range(n+1) if i not in tr]
        for a,b,c,d in it.combinations(rest,4):       # [ab][cd]-[ac][bd]+[ad][bc]=0
            P=[(L(*tr,a,b),L(*tr,c,d)),(-L(*tr,a,c),L(*tr,b,d)),(L(*tr,a,d),L(*tr,b,c))]
            gp(P,cl)
    for t in tris:
        t3=[ix[a] for a in t]; rest=[i for i in range(n+1) if i not in t3]
        for a,b,c in it.combinations(rest,3):         # not positively spanning the plane
            z=[L(*t3,a,b),L(*t3,b,c),L(*t3,c,a)]; cl.append([-x for x in z]); cl.append(z)
    q=lambda f:L(*[ix[a] for a in f],n)
    un=[[q(f)] for f in pos]+[[-q(f)] for f in neg]
    return len(V),cl,un,q
def gp(P,cl):   # the three products are not all + and not all -
    for want in (1,-1):
        for s in it.product((1,-1),repeat=3):
            # product i has sign want if first=s, second=s*want ; forbid it
            c=[]
            for (a,b),e in zip(P,s): c+=[-e*a,-e*want*b]
            c=set(c)
            if not any(-x in c for x in c): cl.append(sorted(c))
def solve(cl,name="cadical153"):
    with Solver(name=name,bootstrap_with=cl) as S: return S.solve()
if __name__=="__main__":
    R=table(); print(len(R),"rules read")
    for nm,T,N in (("P",TP,RP),("Q",TQ,RQ)):
        n,cl,_,_=rank5(N,T,[],[]); print("shape",nm,"vars",n,"without rule satisfiable:",solve(cl))
    for r,p,q in R:
        N,T=(RP,TP) if r[0]=='P' else (RQ,TQ)
        n,cl,un,_=rank5(N,T,p,q); _,_,un2,_=rank5(N,T,q,p)
        print(r,len(p)+len(q),"signs; rule row sat?",solve(cl+un),"reversed sat?",solve(cl+un2,"glucose4"))
