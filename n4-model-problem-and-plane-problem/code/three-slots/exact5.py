# EXACT check (Fractions) of a pattern file (json) or a g5 family file, as vectors in R^5
import sys,json
from fractions import Fraction as F
from itertools import product
def R(x):return F(float(x)).limit_denominator(10**7)
def det3(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def solve(V): # function (y1,y2,v1,v2,1) zero on 3 vectors, v1 given handled by caller
    pass
def load(fn):
    if fn.endswith('.json'):
        from pat import pattern
        d=json.load(open(fn));t=[R(z) for z in d['t']];na,nb,nx,mem,ev=pattern(d['n'],d['k'],d['ev']);ox=4*na;ob=ox+4*nx;op=ob+4*nb+nb+nb+1
        A=[t[4*i:4*i+4] for i in range(na)];X=[t[ox+4*i:ox+4*i+4] for i in range(nx)];B=[t[ob+4*i:ob+4*i+4] for i in range(nb)]
        hs=[t[op+4*j+2] for j in range(len(mem))]
        if not d['mode']&1:
            for a in A:a[0]=F(0)
        if not d['mode']&4:
            for b in B:b[0]=F(0)
        if not d['mode']&2:
            for x in X:x[0]=F(1)
    else:
        L=open(fn).read().split('\n');n,mode,N=map(int,L[0].split());t=[R(z) for z in L[1].split()]
        A=[t[4*i:4*i+4] for i in range(n)];X=[t[4*(n+i):4*(n+i)+4] for i in range(n)];B=[[t[13*n+i]]+t[8*n+3*i:8*n+3*i+3] for i in range(n)]
        mem=[tuple(map(int,l.split()[:3])) for l in L[2:2+N]];hs=[R(l.split()[3]) for l in L[2:2+N]]
    va=[(F(1),a[0],a[1],a[2],a[3]) for a in A];vb=[(b[0],F(1),b[1],b[2],b[3]) for b in B];vx=[(F(1),x[0],x[1],x[2],x[3]) for x in X]
    return va,vb,vx,mem,hs
def root(a,b,x,s): # uphill coordinate where the eliminated form L_abx vanishes at height s
    A=lambda u:(u[0],u[1],u[3]);C=lambda u:(u[0],u[1],u[2]*s+u[4])
    return -det3(A(a)[:2]+(C(a)[2],),A(b)[:2]+(C(b)[2],),A(x)[:2]+(C(x)[2],))/det3(A(a),A(b),A(x))
def main(fn,verbose=True):
    va,vb,vx,mem,hs=load(fn);A=lambda u:(u[0],u[1],u[3])
    D=[det3(A(a),A(b),A(x)) for a in va for b in vb for x in vx];DIR=all(z<0 for z in D)
    cone=all(x[1]-a[1]>0 for a in va for x in vx) and all(1-b[0]*x[1]>0 for b in vb for x in vx) and all(1-a[1]*b[0]>0 for a in va for b in vb) and all(x[1]>0 for x in vx)
    ok=True;pts=[]
    for (a,b,x),s in zip(mem,hs):
        Y=root(va[a],vb[b],vx[x],s);P=va[a][2]*s+va[a][3]*Y+va[a][4];Q=vb[b][2]*s+vb[b][3]*Y+vb[b][4];u,v=va[a][1],vb[b][0]
        y2=(v*P-Q)/(1-u*v);y1=-P-u*y2;z=(y1,y2,s,Y,F(1));d=lambda w:sum(i*j for i,j in zip(z,w))
        ok&=d(va[a])==0==d(vb[b])==d(vx[x]) and all(d(w)>0 for V,j in((va,a),(vb,b),(vx,x)) for i,w in enumerate(V) if i!=j)
        pts.append((s,Y,a,b,x))
    N=len(mem);lin=len({m[:2] for m in mem})==len({(m[0],m[2]) for m in mem})==len({m[1:] for m in mem})==N
    pts.sort();bs=[p[3] for p in pts];runs=sum(i==0 or bs[i]!=bs[i-1] for i in range(N))
    Bc=lambda a,x,s:max(root(va[a],b,vx[x],s) for b in vb)
    cells={}
    for p in pts:cells.setdefault(p[3],[]).append(p)
    quad={}
    for b,c in cells.items():
        for i in c:
            for k in c:
                if i is k:continue
                f=[(p[1]>(q:=Bc(i[2],k[4],p[0])),p[1]<q) for p in c]
                for l,fl in zip(c,f):
                    if l is i or l is k or not fl[0]:continue
                    for h,fh in zip(c,f):
                        if h in(i,k,l) or not fh[1]:continue
                        quad.setdefault(frozenset(((i[2],k[4]),(l[2],h[4]))),set()).add(b)
    rep=sorted((len(v) for v in quad.values()),reverse=True)
    ev=sum(rep)
    # change of order of the two curves seen at member heights, for the most used quadruple
    mx=0
    for q in sorted(quad,key=lambda q:-len(quad[q]))[:3]:
        (a,x),(a2,x2)=list(q);sg=[(Bc(a,x,p[0])>Bc(a2,x2,p[0])) for p in pts];mx=max(mx,sum(u!=v for u,v in zip(sg,sg[1:])))
    print(fn,'a,b,x',len(va),len(vb),len(vx),'members',N,'| EXACT member test',ok,'no shared pair',lin,'DIR',DIR,'cone',cone,'b in one run each',runs==len(set(bs)),'max|a2|%.2f |b1|%.2f'%(max(abs(a[1]) for a in va),max(abs(b[0]) for b in vb)),'| events(3): quadruples',len(rep),'uses',ev,'most cells for one quadruple',rep[:4],'order changes seen',mx,flush=True)
if __name__=='__main__':
    for f in sys.argv[1:]:main(f)
