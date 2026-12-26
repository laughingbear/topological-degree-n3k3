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
for fn in ['../shapes/GRID-5x9-45.json']+['../breaker-calib/found-6x8-%d.json'%i for i in(1,2,3)]:
    d=json.load(open(fn)); cn=d['corner_names']; R=d['rays4']; pos={x:i for i,x in enumerate(cn)}
    nb=sum(x[0]=='b' for x in cn); nc=sum(x[0]=='c' for x in cn)
    print(fn,len(d['members']),'members',nb,'x',nc, cn[:3],cn[-3:])
    # find hub from member list itself: member set as triples of indices
    mem={(t[1],t[2]):t[0] for t in ([sorted(t,key=lambda i:'abc'.index(cn[i][0])) for t in d['members']])}
    bi=[i for i,x in enumerate(cn) if x[0]=='b'];ci=[i for i,x in enumerate(cn) if x[0]=='c']
    hub={}; okh=True
    for (b,c),a in mem.items():
        h=bi.index(b)-ci.index(c); okh&=hub.setdefault(h,a)==a
    print('  complete',len(mem)==nb*nc,'hub depends on j-k only',okh)
    for d1,d2 in((1,3),(3,1)):
        for j0 in range(nb-4):
            for k0 in range(nc-4):
                pt=[]
                miss=[(j,k) for j in(j0,j0+1,j0+3,j0+4) for k in(k0,k0+1,k0+3,k0+4) if (bi[j],ci[k]) not in mem]
                pt=sub(lambda i:R[hub[i]],lambda j:R[bi[j]],lambda k:R[ci[k]],j0,k0,d1,d2)
                r=test(pt,'')
                if r[0]=='degenerate':
                    random.seed(5); r2=test([[x*10**6+random.randint(-9,9) for x in p] for p in pt],''); r=(r,'moved a little:',r2)
                print('  ',(j0,k0,d1,d2),'missing',miss,r,flush=True)
# Pak
q=2**6;M0=4
A=lambda i:[0,0,1,q**(2*i+40)] ;Bv=lambda j:[1,-(M0+j),0,q**(2*j-1+40)];Cv=lambda k:[1,M0+k,q**(2*k),0]
