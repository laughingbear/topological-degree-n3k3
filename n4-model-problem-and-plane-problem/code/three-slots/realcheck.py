# separate check with real vectors: do they satisfy the CNF written by gen?  exact fractions
import sys,random
sys.path.insert(0,'ex/K1')
from fractions import Fraction as F
import numpy as np
from exact5 import load,root
def det(M):
    M=[r[:] for r in M];d=F(1)
    for i in range(5):
        p=next((r for r in range(i,5) if M[r][i]!=0),None)
        if p is None:return F(0)
        if p!=i:M[i],M[p]=M[p],M[i];d=-d
        d*=M[i][i]
        for r in range(i+1,5):
            f=M[r][i]/M[i][i]
            if f:M[r]=[u-f*v for u,v in zip(M[r],M[i])]
    return d
def clauses(fn):
    L=open(fn).read().split('\n');n,m=map(int,L[0].split()[2:]);C=np.zeros((m,6),dtype=np.int32)
    for i in range(m):
        r=[int(z) for z in L[i+1].split()[:-1]];C[i,:len(r)]=r
    return n,C
def check(cnf,vec,nonzero=True):
    n,C=clauses(cnf);K=[list(map(int,l.split())) for l in open(cnf+'.map').read().split('\n')[1:] if l.strip()]
    s=np.zeros(n+1,dtype=np.int32);zero=0;h=[int(z) for z in open(cnf+'.map').readline().split()]
    N,oB,oX,oT,U2,U3=h
    for i,k in enumerate(K):
        if len(k)==2: d=det([vec[k[0]],vec[k[1]],vec[oT],vec[U2],vec[U3]])
        else: d=det([vec[z] for z in k])
        s[i+1]=(d>0)-(d<0);zero+=d==0
    sat=(np.sign(C)*s[np.abs(C)]>0).any(axis=1);return zero,int((~sat).sum()),np.where(~sat)[0],len(C)
def V(ts):return [[F(0),F(0),F(1),F(0),-t] for t in ts]+[[F(0),F(0),F(0),F(1),F(0)],[F(0),F(0),F(0),F(0),F(1)]]
rnd=random.Random(5)
def pert(v,k):return [v[0],v[1]]+[z+F(rnd.randint(-1000,1000),k) for z in v[2:]]
if __name__=='__main__':
    for f,cnf,tau in (('slot_3_2_v0','cnf/ex_S.cnf',F(0)),('slot_3_2_v2','cnf/ex_B.cnf',F(-3,2))):
        va,vb,vx,mem,hs=load('ex/K1/eq/'+f);k=10**9
        A=[pert(v,k) for v in va[:3]];B=[pert(v,k) for v in vb[:3]];X=[pert(v,k) for v in vx[:6]]
        print(f,'zeros, violated, , clauses',check(cnf,A+B+X+V([tau]))[0:2], 'wrong separator (must fail):',check(cnf,A+B+X+V([tau+30]))[1])
    # random real vectors: every GP clause must hold (member and symmetry clauses stand at the end of the file)
    import re
    for l,b in (('S',0),('B',1)):
        out=open(f'cnf/A_{l}.gen').read();me=int(re.search(r'member\+sym (\d+)',out).group(1));worst=0;z0=0
        for _ in range(12):
            r=lambda c=1:F(rnd.randint(-10**6,10**6),10**6)*c
            A=[[F(1),r()*F(9,10)*b,r(),r(F(1,3)),r()] for _ in range(3)];B=[[r()*F(9,10)*b,F(1),r(),r(F(1,3)),r()] for _ in range(3)]
            X=[[F(1),F(1),r(),-F(40)+r(),r()] for _ in range(3)]
            z,bad,w,m=check(f'cnf/A_{l}.cnf',A+B+X+V(sorted([r(),r()])));z0+=z;worst=max(worst,sum(1 for i in w if i<m-me))
        print('random vectors',l,'zeros',z0,'violated GP clauses',worst)
