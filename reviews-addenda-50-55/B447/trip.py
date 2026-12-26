# rules against real triples: exact dets, common heights decided by LP (margin), general position
import random,itertools as I,numpy as np
from scipy.optimize import linprog
import t2
random.seed(3)
def det(M):
    return round(np.linalg.det(np.array(M,float)))
def idet(m):
    if len(m)==1:return m[0][0]
    return sum((-1)**j*m[0][j]*idet([r[:j]+r[j+1:] for r in m[1:]]) for j in range(len(m)))
st={}
for sh in 'PQ':
    T=t2.SH[sh];n=7 if sh=='P' else 8
    for tr in range(700):
        X=[[random.randint(-60,60) for _ in range(4)] for _ in range(n)]
        # common heights: h (n), y (3x4); maximise margin
        A=[];Ae=[]
        for t,U in enumerate(T):
            for p in range(1,n+1):
                r=[0]*(n+13);r[p-1]=-1
                for i in range(4): r[n+4*t+i]=X[p-1][i]/60
                if p in U:Ae.append(r)
                else: r[-1]=1;A.append(r)
        L=linprog([0]*(n+12)+[-1],A_ub=A,b_ub=[0]*len(A),A_eq=Ae,b_eq=[0]*len(Ae),bounds=[(-1,1)]*n+[(-50,50)]*12+[(0,1)])
        yes=L.x is not None and L.x[-1]>1e-6
        sg={q:idet([X[i-1] for i in q]) for q in I.combinations(range(1,n+1),4)}
        if 0 in sg.values(): continue
        # all namings: relabel triangles' corners
        fire=False
        perms=[]
        if sh=='P':
            for a in ((1,2,3,4,5,6,7),(2,1,3,6,7,4,5)):
                for b in(0,1):
                    for c in(0,1):
                        q=list(a)
                        if b:q[3],q[4]=q[4],q[3]
                        if c:q[5],q[6]=q[6],q[5]
                        perms.append(q)
        else:
            for a in ((1,2,3,4,5),(1,4,5,2,3)):
                for b in(0,1):
                    for c in(0,1):
                        for d in I.permutations((6,7,8)):
                            q=list(a)
                            if b:q[1],q[2]=q[2],q[1]
                            if c:q[3],q[4]=q[4],q[3]
                            perms.append(q+list(d))
        def s(q):
            k,g=t2.srt(q);return g*(1 if sg[k]>0 else -1)
        for m in perms:
            for k,(pl,mi) in t2.RULES.items():
                if k[0]!=sh:continue
                v={s(tuple(m[i-1] for i in x)) for x in pl}|{-s(tuple(m[i-1] for i in x)) for x in mi}
                if len(v)==1: fire=True
        st[sh,yes,fire]=st.get((sh,yes,fire),0)+1
for k in sorted(st):print('shape',k[0],'common heights',k[1],'rule fires',k[2],st[k])
