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
for fn in ['../breaker-calib/found-6x8-%d.json'%i for i in(1,2,3)]:
    d=json.load(open(fn)); cn=d.get('corner_names') or ['b%d'%i for i in range(6)]+['c%d'%i for i in range(8)]+['a']*(len(d['rays4'])-14); R=d['rays4']; pos={x:i for i,x in enumerate(cn)}
    nb=sum(x[0]=='b' for x in cn); nc=sum(x[0]=='c' for x in cn)
    print(fn,len(d['members']),'members',nb,'x',nc, cn[:3],cn[-3:])
    # find hub from member list itself: member set as triples of indices
    mem={(t[1],t[2]):t[0] for t in ([sorted(t,key=lambda i:'abc'.index(cn[i][0])) for t in d['members']])}
    bi=[i for i,x in enumerate(cn) if x[0]=='b'];ci=[i for i,x in enumerate(cn) if x[0]=='c']
    hub={}; okh=True
    for (b,c),a in mem.items():
        h=bi.index(b)-ci.index(c); okh&=hub.setdefault(h,a)==a
    print('  complete',len(mem)==nb*nc,'hub depends on j-k only',okh)
    for d1,d2 in((1,3),):
        for j0 in range(nb-4):
            for k0 in range(nc-4):
                pt=[]
                miss=[(j,k) for j in(j0,j0+1,j0+3,j0+4) for k in(k0,k0+1,k0+3,k0+4) if (bi[j],ci[k]) not in mem]
                pt=sub(lambda i:R[hub[i]],lambda j:R[bi[j]],lambda k:R[ci[k]],j0,k0,d1,d2)
                r=test(pt,'')
                if r[0]=='degenerate':
                    random.seed(5); r2=test([[x*10**6+random.randint(-9,9) for x in p] for p in pt],''); r=(r,'moved a little:',r2)
                print('  ',(j0,k0,d1,d2),'missing',miss,r,flush=True)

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
    s=q**60
    # A_i=(0,0,1,q^(2i)) with hub i=2(j-k); B_j=(1,-(M0+j),0,q^(2j-1)); scaled by s to be whole numbers
    a=lambda h:[0,0,s,int(q**(2*h+30))*s//q**30]
    b=lambda j:[s,-(M0+j)*s,0,s*q**(2*j-1)]
    c=lambda k:[s,(M0+k)*s,s*q**(2*k),0]
    for which in ('i=j-k','i=k-j'):
        pt=sub((lambda i:a(i)) if which=='i=j-k' else (lambda i:a(-i)),lambda j:b(2*j),lambda k:c(2*k),j0,k0,d1,d2)
        z=sum(det([pt[i] for i in Q4])==0 for Q4 in quads)
        yield which,'zero dets before the move',z,test([mv(p) for p in pt],''),'direct count of unequal positions of 35:',direct([mv(p) for p in pt])
for hub2 in (1,2):
  for r in pak(1,1,1,3,6): print(r)
  break
print('random points: rank-5 answer against heights by LP')
rng=random.Random(11); cnt={}
def heights(pts,key):
    k=len(pts); # vars h_p, y_t (4 each), maximise margin s
    nv=k+12+1; Aeq=[];Aub=[]
    for t,tr in enumerate(key):
        for p in range(k):
            row=[0]*nv
            for i in range(4): row[k+4*t+i]=pts[p][i]
            row[p]=-1
            if p in tr: Aeq.append(row)
            else: row[-1]=1; Aub.append(row)
    r=linprog([0]*(nv-1)+[-1],A_ub=Aub,b_ub=[0]*len(Aub),A_eq=Aeq,b_eq=[0]*len(Aeq),bounds=[(-1000,1000)]*(nv-1)+[(None,1)])
    return r.x is not None and r.x[-1]>1e-7
for key in BY:
    R=r5(key); k=R.k
    for _ in range(400):
        pts=[[rng.randint(-99,99) for _ in range(4)] for _ in range(k)]
        sg={x:det([pts[i] for i in x]) for x in R.quads}
        if 0 in sg.values(): continue
        ok=R.core({x:(1 if v>0 else -1) for x,v in sg.items()}) is None
        h=heights(pts,key); cnt[key,'signs allow' if ok else 'signs forbid','heights' if h else 'no heights']=cnt.get((key,'signs allow' if ok else 'signs forbid','heights' if h else 'no heights'),0)+1
for x in sorted(cnt.items()): print(x)
