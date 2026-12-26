import json,sys,random
import numpy as np
from math import prod
from scipy.optimize import linprog
from enc import *
def det(M):
    a,b,c,d=M
    m=lambda p,q,i,j:p[i]*q[j]-p[j]*q[i]
    return (m(a,b,0,1)*m(c,d,2,3)-m(a,b,0,2)*m(c,d,1,3)+m(a,b,0,3)*m(c,d,1,2)+m(a,b,1,2)*m(c,d,0,3)-m(a,b,1,3)*m(c,d,0,2)+m(a,b,2,3)*m(c,d,0,1))
assert det([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]])==1 and det([[2,1,0,3],[0,1,5,0],[1,0,1,0],[0,2,0,1]])==round(np.linalg.det([[2,1,0,3],[0,1,5,0],[1,0,1,0],[0,2,0,1]]))
E=Enc(None); GC=E.G();FC=E.F()
inv={v:q for q,v in E.lit.items()}
def test(pt,label):
    # pt: list of 17 int vectors
    sg={}; z=0
    for q in quads:
        x=det([pt[i] for i in q]); z+=x==0; sg[E.lit[q]]=(x>0)-(x<0)
    if z: return ('degenerate',z)
    val=lambda l: sg[l] if l>0 else -sg[-l]
    g=sum(all(val(l)<0 for l in c) for c in GC); f=sum(all(val(l)<0 for l in c) for c in FC)
    fire={}
    for key,l in TR:
        m=l[0];R=r5(key); co=R.core({q:val(E.L(*[m[i] for i in q])) for q in R.quads})
        if co: fire[key]=fire.get(key,0)+1
    gl=0
    E9=Enc(list(WIN.values()))
    seen={}
    for q in quads: seen.setdefault(abs(E9.lit[q]),set()).add(sg[E.lit[q]]*(1 if E9.lit[q]>0 else -1))
    gl=sum(len(s)>1 for s in seen.values())
    return ('G broken',g,'F broken',f,'rules fire on triples (of 560)',sum(fire.values()),'classes with unequal signs',gl,'of',E9.classes)
def sub(a,b,c,j0,k0,d1,d2):
    out=[]
    for (t,x,y) in names:
        out.append(a(j0-k0+x*d1+y*d2) if t=='a' else b(j0+x*d1+y*d2) if t=='b' else c(k0+x*d1+y*d2))
    return out
tot=0
def direct(pt):
    un=0
    for pos in I.combinations(range(7),4):
        x={ (lambda v:(v>0)-(v<0))(det([pt[w[i]] for i in pos])) for w in WIN.values()}
        un+=len(x)>1
    return un
print('PAK, moved a little; q=64')
q=64;M0=4
def pak(j0,k0,d1,d2,eps,seed=3):
    # members j-k even in Pak: use indices 2j,2k, hub 2(j-k)
    random.seed(seed)
    mv=lambda v:[x*10**eps+random.randint(-9,9)*(1) for x in v]
    s=q**80
    # A_i=(0,0,1,q^(2i)) with hub i=2(j-k); B_j=(1,-(M0+j),0,q^(2j-1)); scaled by s to be whole numbers
    a=lambda h:[0,0,s,s*q**(4*h+40)//q**40]
    b=lambda j:[s,-(M0+j)*s,0,s*q**(2*j-1)]
    c=lambda k:[s,(M0+k)*s,s*q**(2*k),0]
    for which in ('i=j-k','i=k-j'):
        pt=sub((lambda i:a(i)) if which=='i=j-k' else (lambda i:a(-i)),lambda j:b(2*j),lambda k:c(2*k),j0,k0,d1,d2)
        z=sum(det([pt[i] for i in Q4])==0 for Q4 in quads)
        yield which,'zero dets before the move',z,(lambda P:(test(P,''),'direct',direct(P)))([mv(p) for p in pt])
for hub2 in (1,2):
  for r in pak(1,1,1,3,300): print(r)
  break

print('q=1024, other place'); q=1024
for r in pak(3,2,3,1,300): print(r)
