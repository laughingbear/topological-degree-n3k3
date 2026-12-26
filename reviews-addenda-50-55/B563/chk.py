# B563, own program (not derived from gen.cpp). Sign conditions for a=(1,a2,p), b=(b1,1,q), x=(1,1,w), helpers T_j=(0,0,1,0,-t_j), U2=e4, U3=e5.
import itertools as it, random, sys, time
from fractions import Fraction as F
from pysat.solvers import Solver
class Model:
    def __init__(s,nx,nT,bent,na=3,nb=3,DIR=True,extra=False):
        s.kind=['a']*na+['b']*nb+['x']*nx+['T']*nT+['U2','U3']
        s.a=list(range(na));s.b=list(range(na,na+nb));s.x=list(range(na+nb,na+nb+nx));s.T=list(range(na+nb+nx,na+nb+nx+nT))
        s.U2=s.T[-1]+1 if nT else na+nb+nx;s.U3=s.U2+1;s.N=s.U3+1;s.bent=bent;s.DIR=DIR;s.extra=extra
        s.var={};s.key=[None];s.memo={}
    def new(s,k):
        if k not in s.var:s.key.append(k);s.var[k]=len(s.key)-1
        return s.var[k]
    # returns (kind,value): ('c',0/+1/-1) or ('v',+-variable), for an increasing 5-tuple
    def base(s,t):
        if t in s.memo:return s.memo[t]
        O=[e for e in t if e<=(s.x[-1])];H=[e for e in t if e>s.x[-1]];ko=[s.kind[e] for e in O];kh=[s.kind[e] for e in H]
        flat=len([h for h in kh if h!='U2'])        # helpers in the plane (height, constant)
        if len(H)>3 or flat>2:r=('c',0)
        elif set(ko)=={'x'} or (not s.bent and len(set(ko))==1):r=('c',0)   # first two coordinates all proportional
        elif len(H)==3:r={'ab':('c',1),'ax':('c',1),'bx':('c',-1)}.get(''.join(ko)) or ('v',s.new(('minor',)+tuple(O)))
        elif s.DIR and ''.join(ko)=='abx' and kh==['T','U3']:r=('c',1)
        elif s.DIR and s.extra and ''.join(ko)=='abx' and kh==['T','T']:r=('c',-1)
        else:r=('v',s.new(t))
        s.memo[t]=r;return r
    def sg(s,*t):
        if len(set(t))<5:return('c',0)
        inv=sum(t[i]>t[j] for i in range(5) for j in range(i+1,5));k,v=s.base(tuple(sorted(t)));return(k,-v if inv&1 else v)
    def gp(s,maxhub):
        """all relations [cde ab][cde fg]-[cde af][cde bg]+[cde ag][cde bf]=0 ; block every sign vector whose three products cannot sum to 0"""
        out=[];cache={};R=range(s.N);isx=[k=='x' for k in s.kind];n=0
        for C in it.combinations(R,3):
            h=sum(isx[e] for e in C)
            if h>maxhub:continue
            rest=[e for e in R if e not in C]
            m={p:s.sg(*C,*p) for p in it.combinations(rest,2)}
            for a,b,c,d in it.combinations(rest,4):
                if h+isx[a]+isx[b]+isx[c]+isx[d]>maxhub:continue
                T=[(m[a,b],m[c,d],1),(m[a,c],m[b,d],-1),(m[a,d],m[b,c],1)]
                vs=[];shape=[]
                for p,q,e in T:
                    if p==('c',0) or q==('c',0):continue
                    fs=[]
                    for k,v in(p,q):
                        if k=='c':e*=v
                        else:
                            if v<0:e=-e
                            v=abs(v)
                            if v not in vs:vs.append(v)
                            fs.append(vs.index(v))
                    shape.append((e,tuple(fs)))
                if not shape:continue
                n+=1;key=(len(vs),tuple(shape))
                if key not in cache:
                    bad=[]
                    for z in it.product((1,-1),repeat=len(vs)):
                        val=set()
                        for e,fs in shape:
                            for f in fs:e*=z[f]
                            val.add(e)
                        if len(val)==1:bad.append(z)      # all remaining products have the same strict sign: impossible
                    cache[key]=bad
                for z in cache[key]:out.append([-v if y>0 else v for v,y in zip(vs,z)])
        s.ngp=n;return out
    def member(s,a,b,x,slot,charts=(1,)):
        """exact criterion written another way: the signed images in the plane R^5/(a,b,x) lie in an open half plane iff one of them is
        the clockwise-most: all others lie strictly to its left. charts: sign of the functional on U3 (height = value on third / value on fifth)."""
        out=[];sel=[]
        for ch in charts:
            E=[(e,1) for e in s.a+s.b+s.x if e not in(a,b,x)]+[(s.U3,ch)]+[(T,ch*(1 if slot>j else -1)) for j,T in enumerate(s.T)]
            for r,er in E:
                y=s.new(('sel',a,b,x,ch,r));sel.append(y)
                for q,eq in E:
                    if q==r:continue
                    k,v=s.sg(a,b,x,r,q);v*=er*eq
                    if k=='v':out.append([-y,v])
                    elif v<=0:out.append([-y])
        out.append(sel);return out
def det(M):
    M=[list(r) for r in M];d=F(1);n=len(M)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None:return F(0)
        if p!=i:M[i],M[p]=M[p],M[i];d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=F(M[r][i])/M[i][i]
            if f:M[r]=[u-f*v for u,v in zip(M[r],M[i])]
    return d
def chirotope(m,V):
    """sign of every variable at real vectors V; also checks the table of zeros and fixed signs. -> (assignment, errors)"""
    val={};err=[]
    for t in it.combinations(range(m.N),5):
        k,v=m.base(t);d=det([V[e] for e in t]);z=(d>0)-(d<0)
        if k=='c':
            if v!=z:err.append((t,v,z))
        else:
            if z==0:err.append((t,'accidental/unlisted zero'))
            if val.setdefault(abs(v),z*(1 if v>0 else -1))!=z*(1 if v>0 else -1):err.append((t,'minor'))
    return val,err
def helpers(ts):return [(0,0,1,0,-t) for t in ts]+[(0,0,0,1,0),(0,0,0,0,1)]
def solve(cl,name='cadical153',assume=()):
    t=time.time()
    with Solver(name=name,bootstrap_with=cl) as S:
        r=S.solve(assumptions=list(assume));mod=S.get_model() if r else None
    return('POSSIBLE for the signs' if r else 'IMPOSSIBLE',round(time.time()-t,1),mod)
