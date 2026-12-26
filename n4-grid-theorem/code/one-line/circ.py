from fractions import Fraction as F
import random
# exact: is there lam>=0 with cols*lam=0 and weight(lam)=1 ?  (cols: list of (vector, weight 0/1))
def farkas(cols,dim):
    n=len(cols); m=dim+1
    # tableau phase 1, Bland
    A=[[F(c[0][i]) for c in cols]+[F(0)] for i in range(dim)]+[[F(c[1]) for c in cols]+[F(1)]]
    basis=[-1]*m   # artificials
    z=[sum(A[i][j] for i in range(m)) for j in range(n+1)]
    while True:
        e=next((j for j in range(n) if z[j]>0),None)
        if e is None: break
        best=None
        for i in range(m):
            if A[i][e]>0:
                r=A[i][n]/A[i][e]
                key=(r,basis[i])
                if best is None or key<best[0]: best=(key,i)
        if best is None: raise RuntimeError('unbounded')
        r=best[1]; pv=A[r][e]; A[r]=[v/pv for v in A[r]]
        for i in range(m):
            if i!=r and A[i][e]!=0:
                k=A[i][e]; A[i]=[a-k*b for a,b in zip(A[i],A[r])]
        k=z[e]; z=[a-k*b for a,b in zip(z,A[r])]
        basis[r]=e
    return z[n]==0
def general_rows(T,rays):
    """T: 3 tuples of ray names -> columns for unknown (D12,D23)"""
    cols=[]
    def put(i,j,f):  # difference y_j-y_i given by coefficient pair f
        for X in T[i]:
            v=rays[X]; sh = X in T[j]
            s=-1
            vec=[s*f[0]*c for c in v]+[s*f[1]*c for c in v]
            cols.append((vec,0 if sh else 1))
            if sh: cols.append(([-a for a in vec],0))
        for X in T[j]:
            if X in T[i]: continue
            v=rays[X]; cols.append(([f[0]*c for c in v]+[f[1]*c for c in v],1))
    put(0,1,(1,0)); put(1,2,(0,1)); put(0,2,(1,1))
    return cols
def circle_general(T,rays): return farkas(general_rows(T,rays),8)
def crossing_general(T1,T2,rays):
    cols=[]
    for X in T1:
        v=[-c for c in rays[X]]; sh=X in T2
        cols.append((v,0 if sh else 1))
        if sh: cols.append(([-c for c in v],0))
    for X in T2:
        if X not in T1: cols.append((list(rays[X]),1))
    return farkas(cols,4)
# normal form (N): member=(t,j,k); P_j: zeta=b x - beta eta ; Q_k: zeta = c chi + gamma eta ; vector d=(x,eta,zeta,chi)
def nf_rows(M,pos,pairs):
    tt,bb,be,cc,ga=pos; cols=[]
    n=2 if len(M)==3 else 1
    def add(vec,f,eq):
        v=[a*f[0] for a in vec]+([a*f[1] for a in vec] if n==2 else [])
        cols.append((v,0 if eq else 1))
        if eq: cols.append(([-a for a in v],0))
    for (i,j,f) in pairs:
        (t1,j1,k1),(t2,j2,k2)=M[i],M[j]
        P=lambda j:(bb[j],-be[j],0,0); Q=lambda k:(0,ga[k],0,cc[k]); Z=(0,0,1,0)
        sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
        add(sub(Z,P(j1)),f,j1==j2)            # zeta>=P1
        if j1!=j2: add(sub(P(j2),Z),f,False)  # zeta<=P2
        add(sub(Q(k1),Z),f,k1==k2)            # zeta<=Q1
        if k1!=k2: add(sub(Z,Q(k2)),f,False)  # zeta>=Q2
        a=(-tt[t1],0,0,1); add(a,f,t1==t2)    # chi>=t1 x
        if t1!=t2: add((tt[t2],0,0,-1),f,False)
    return cols,4*n
def circle_nf(M,pos):
    c,d=nf_rows(M,pos,[(0,1,(1,0)),(1,2,(0,1)),(0,2,(1,1))]); return farkas(c,d)
def crossing_nf(a,b,pos):
    c,d=nf_rows([a,b],pos,[(0,1,(1,0))]); return farkas(c,d)
def rays_of(pos):
    tt,bb,be,cc,ga=pos; R={}
    for i,t in enumerate(tt): R['A',i]=(0,0,1,t)
    for j in range(len(bb)): R['B',j]=(-F(1)/bb[j],-F(be[j])/bb[j],0,1)
    for k in range(len(cc)): R['C',k]=(F(1)/cc[k],-F(ga[k])/cc[k],1,0)
    return R
def names(m): return (('A',m[0]),('B',m[1]),('C',m[2]))
