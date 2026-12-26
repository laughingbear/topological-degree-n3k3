import sys,itertools,math
from fractions import Fraction as F
from z3 import *
def load(fn,J,K,mode):
    d={}
    for l in open(fn):
        w=l.split()
        if w and w[0] in('logb','logbeta','logc','loggam','logt'): d[w[0]]=[F(math.exp(float(x))).limit_denominator(10**14) if abs(float(x))<20 else F(math.exp(float(x))) for x in w[1:]]
    mem=[((k-j+J-1) if mode==0 else (j-k+K-1),j,k) for j in range(J) for k in range(K)]
    return d,mem
def Rq(x): return Q(x.numerator,x.denominator)
class Conf:
    def __init__(s,d): s.b=d['logb'];s.be=d['logbeta'];s.c=d['logc'];s.g=d['loggam'];s.t=d['logt']
    def P(s,j,v): return Rq(s.b[j])*v[0]-Rq(s.be[j])*v[1]
    def Qf(s,k,v): return Rq(s.c[k])*v[3]+Rq(s.g[k])*v[1]
    # v=(x,eta,zeta,chi)
    def allowed(s,m1,m2,v):
        out=[]
        def le(a,b,st): out.append(a==b if st else a<b)
        x,e,z,c=v
        le(s.P(m1[1],v),z,m1[1]==m2[1]); le(z,s.P(m2[1],v),m1[1]==m2[1])
        le(s.Qf(m2[2],v),z,m1[2]==m2[2]); le(z,s.Qf(m1[2],v),m1[2]==m2[2])
        le(Rq(s.t[m1[0]])*x,c,m1[0]==m2[0]); le(c,Rq(s.t[m2[0]])*x,m1[0]==m2[0])
        return out
def vec(n): return [Real(f'{n}{i}') for i in range(4)]
def before(C,m1,m2):
    S=Solver(); v=vec('d'); S.add(C.allowed(m1,m2,v)+[v[0]==1]); return S.check()==sat
def order(C,mem):
    n=len(mem);bad=[];B={}
    for i,j in itertools.combinations(range(n),2):
        a,b=mem[i],mem[j]
        if a[0]<=b[0] and before(C,a,b): B[i,j]=1
        elif b[0]<=a[0] and before(C,b,a): B[i,j]=-1
        else: bad.append((a,b))
    return B,bad
def circle(C,m1,m2,m3):
    S=Solver();u=vec('u');w=vec('w');S.add(C.allowed(m1,m2,u)+C.allowed(m2,m3,w)+C.allowed(m1,m3,[u[i]+w[i] for i in range(4)])+[u[0]>0,w[0]>0]);return S.check()==unsat
if __name__=='__main__':
    fn,J,K,mode=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
    d,mem=load(fn,J,K,mode);C=Conf(d);B,bad=order(C,mem);print('crossing pairs',len(bad))
    import functools
    if not bad:
        idx=sorted(range(len(mem)),key=functools.cmp_to_key(lambda i,j:0 if i==j else (-B[i,j] if i<j else B[j,i])))
        tot=0;pat={}
        for a,b,c in itertools.combinations(idx,3):
            if circle(C,mem[a],mem[b],mem[c]):
                tot+=1;print(mem[a],mem[b],mem[c]) if tot<40 else None
        print('circles',tot,'of',math.comb(len(mem),3))
