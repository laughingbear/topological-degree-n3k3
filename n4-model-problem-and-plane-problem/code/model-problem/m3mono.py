# small M3 examples by LP: rows alternate R (k>f+g) / U (k<f+g) across 0<=x<=1. certified exactly afterwards.
import numpy as np,sys;from scipy.optimize import linprog;from scipy.sparse import coo_matrix;from fractions import Fraction as F
NR=int(sys.argv[1]);bx=[F(b) for b in sys.argv[2].split(',')]   # inner breakpoints 0..1
eps=F(3,20);ys=[F(t) for t in sys.argv[4].split(',')]
typ=sys.argv[5];Rr=[i for i in range(NR) if typ[i]=='R'];Ur=[i for i in range(NR) if typ[i]=='U'];m=len(bx)-1
idx={};nm=[]
def var(k):
    if k not in idx:idx[k]=len(nm);nm.append(k)
    return idx[k]
# planes: ('p',i,c) c=0..m-1 (c=0 replaced by the zero piece), ('q',i,c) c=-1..m-1 (last inner: zero piece), ('w',j,c)
Pk=[('p',i,c) for i in Rr for c in range(1,m)];Qk=[('q',i,c) for i in Rr for c in range(-1,m-1)]
Wk=[('w',j,c) for j in Ur for c in (0,m)]
for k in Pk+Qk+Wk:var(k)
con=[] # (pt, list of (sign,plane), rhs): sum sign*plane(pt) <= rhs ; fixed planes given as triples
Z=(F(0),)*3;PH=(F(1),F(0),F(0));QH=(F(-1),F(0),F(1));SC=F(int(sys.argv[3]) if len(sys.argv)>3 else 1000)
PH=tuple(SC*a for a in PH);QH=tuple(SC*a for a in QH)
allP=Pk+[Z,PH];allQ=Qk+[Z,QH]
def le(pt,pos,neg,r):con.append((pt,[(1,a) for a in pos]+[(-1,a) for a in neg],r))
for k in Pk:
    for y in(min(ys),max(ys)):le((F(0),F(y)),[],[k],F(-1,10**3))
for k in Qk:
    for y in(min(ys),max(ys)):le((F(1),F(y)),[],[k],F(-1,10**3))
def Useg(w,pts):
    for z in pts:
        for p in allP:
            for q in allQ:le(z,[w],[p,q],F(-1))
def Rseg(p,q,pts):
    for z in pts:
        for w in Wk:le(z,[p,q],[w],F(-1))
for i in Rr:
    y=ys[i]
    for c in range(m):Rseg(('p',i,c) if c else Z,('q',i,c) if c<m-1 else Z,[(bx[c],y),(bx[c+1],y)])
    Rseg(PH,('q',i,-1),[(-eps,y),(F(0),y)])
    Rseg(PH,('q',i,-1),[(-eps,ys[max(i-1,0)]),(-eps,ys[min(i+1,NR-1)])])
for j in Ur:
    y=ys[j]
    for c in range(m):Useg(('w',j,0),[(bx[c],y),(bx[c+1],y)])
    Useg(('w',j,m),[(F(1),y),(1+eps,y),(1+eps,ys[max(j-1,0)]),(1+eps,ys[min(j+1,NR-1)])])
MONO=[(p,q,w) for p in allP for q in allQ for w in Wk]
I=[];J=[];V=[];b=[]
for r,(z,T,rh) in enumerate(con):
    d=float(rh);zz=(float(z[0]),float(z[1]),1.)
    for s,a in T:
        if isinstance(a[0],str):
            for t in range(3):
                if zz[t]:I.append(r);J.append(3*idx[a]+t);V.append(s*zz[t])
        else:d-=s*sum(float(a[t])*zz[t] for t in range(3))
    b.append(d)
for p,q,w in MONO:
    r=len(b);d=0.
    for s_,a in ((-1,p),(-1,q),(1,w)):
        if isinstance(a[0],str):I.append(r);J.append(3*idx[a]);V.append(float(s_))
        else:d-=s_*float(a[0])
    b.append(d)
nv=3*len(nm);A=coo_matrix((V,(I,J)),shape=(len(b),nv)).tocsr()
B=float(sys.argv[6]);res=linprog(np.zeros(nv),A_ub=A,b_ub=b,bounds=[(-B,B)]*nv,method='highs')
print('NR',NR,'sizes',len(allP),len(allQ),len(Wk),'constraints',len(con),res.message[:60],flush=True)
if res.status==0:
    x=[F(round(v*1000),1000) for v in res.x];val=lambda a,z:(lambda t:t[0]*z[0]+t[1]*z[1]+t[2])(tuple(x[3*idx[a]:3*idx[a]+3]) if isinstance(a[0],str) else a)
    bad=max(sum(s*val(a,z) for s,a in T)-rh for z,T,rh in con);print('EXACT worst slack (must be < 1):',float(bad),'max coefficient',float(max(map(abs,x))))
    if bad<1 :
        fn=f'M3mono_{NR}.txt';open(fn,'w').write('\n'.join([f'{len(allP)} {len(allQ)} {len(Wk)}']+[' '.join(str(c) for c in (tuple(x[3*idx[a]:3*idx[a]+3]) if isinstance(a[0],str) else a)) for a in allP+allQ+Wk]));print('saved',fn,'runs >=',NR-1)
