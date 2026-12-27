# (UP) -> plane picture. Exact integers only. Raw vectors (z1,z2,v,h1,h2): v = uphill form (>0 on A,B, <0 on X).
import random, itertools, sys, math
from functools import cmp_to_key
def det3(p,q,r): return p[0]*(q[1]*r[2]-q[2]*r[1])-p[1]*(q[0]*r[2]-q[2]*r[0])+p[2]*(q[0]*r[1]-q[1]*r[0])
sg=lambda x:(x>0)-(x<0)
def gen(na,nx,nb,rng,M=30,mode='raw'):
    """setting of P1099 sec.1 + uphill hyperplane tilted at random; ratios free"""
    while 1:
        A=[(rng.randint(1,M),rng.randint(-M,M)) for _ in range(na)]
        B=[(rng.randint(-M,M),rng.randint(1,M)) for _ in range(nb)]
        X=[(rng.randint(1,M),rng.randint(1,M)) for _ in range(nx)]
        d=lambda p,q:p[0]*q[1]-p[1]*q[0]
        # pull a's down, b's left as needed: keep those that satisfy the three determinant conditions
        if all(d(a,b)>0 for a in A for b in B) and all(d(a,x)>0 for a in A for x in X) and all(d(x,b)>0 for x in X for b in B): break
        M+=1
    P=[];g=[]
    for G,L in(('A',A),('X',X),('B',B)):
        for z in L:
            v=rng.randint(1,M); v=-v if G=='X' and mode!='nodir' else v
            if mode=='nodir' and rng.random()<.5: v=-v
            P.append((z[0],z[1],v,rng.randint(-M*M,M*M),rng.randint(-M*M,M*M))); g.append(G)
    return P,g
class C:
    def __init__(s,P,g):
        s.P=P;s.g=g;n=s.n=len(P);s.idx={k:[i for i in range(n) if g[i]==k] for k in 'AXB'}
        s.d3={};
        for t in itertools.combinations(range(n),3): s.d3[t]=det3(*[P[i][:3] for i in t])
        s.D={}
        for q in itertools.combinations(range(n),4):
            # det of rows (z1,z2,v,h) expanded along h: sum (-1)^(i+3) h_i det3(rest)
            c=[(-1)**(i+3)*s.d3[q[:i]+q[i+1:]] for i in range(4)]
            s.D[q]=(sum(c[i]*P[q[i]][3] for i in range(4)),sum(c[i]*P[q[i]][4] for i in range(4)))
        s.ok=all(v!=0 for v in s.d3.values()) and all(v!=(0,0) for v in s.D.values())
        if not s.ok:return
        dirs=[]
        for (p,q) in s.D.values(): dirs+= [(-q,p),(q,-p)]
        hf=lambda u:0 if (u[1]>0 or (u[1]==0 and u[0]>0)) else 1
        def cmp(u,w):
            if hf(u)!=hf(w): return hf(u)-hf(w)
            return -sg(u[0]*w[1]-u[1]*w[0])
        dirs.sort(key=cmp_to_key(cmp))
        U=[dirs[0]]
        for u in dirs[1:]:
            if cmp(U[-1],u)!=0: U.append(u)
        s.simple=len(U)==len(dirs)
        s.T=[]
        for i in range(len(U)):
            u,w=U[i],U[(i+1)%len(U)]
            a,b=max(map(abs,u)),max(map(abs,w))
            s.T.append((u[0]*b+w[0]*a,u[1]*b+w[1]*a))   # strictly between (gap<pi)
    def side(s,T,c,h):
        """sign of (height of c) - (plane through T) , positively scaled vectors; T sorted"""
        q=tuple(sorted(T+(c,)));p,r=s.D[q];v=p*h[0]+r*h[1]
        k=q.index(c); # move row c to last: 3-k swaps ; det(T,c|h)= d3(T)*(height above plane)
        return sg(v)*(-1)**(3-k)*sg(s.d3[T])
    def low(s,R,h,trans=True):
        Rs=set(R)
        it=(tuple(sorted(t)) for t in itertools.product(*[[i for i in R if s.g[i]==k] for k in 'AXB'])) if trans else itertools.combinations(sorted(R),3)
        return [t for t in it if all(s.side(t,c,h)>0 for c in R if c not in t)]
    def raw_members(s):
        """members straight from the definition in R^5: a form 0 on a,b,x, >0 on the rest; no plan, no time"""
        out=set()
        from fractions import Fraction as F
        for t in itertools.product(*[s.idx[k] for k in 'AXB']):
            M=[[F(x) for x in s.P[i]] for i in t];piv=[];r=0
            for c in range(5):
                k=next((i for i in range(r,3) if M[i][c]!=0),None)
                if k is None: continue
                M[r],M[k]=M[k],M[r];pv=M[r][c];M[r]=[x/pv for x in M[r]]
                for i in range(3):
                    if i!=r and M[i][c]!=0:
                        f=M[i][c];M[i]=[x-f*y for x,y in zip(M[i],M[r])]
                piv.append(c);r+=1
                if r==3:break
            if r<3: continue
            fr=[c for c in range(5) if c not in piv];bs=[]
            for f in fr:
                w=[F(0)]*5;w[f]=F(1)
                for i,c in enumerate(piv): w[c]=-M[i][f]
                bs.append(w)
            N=[tuple(sum(x*y for x,y in zip(b,s.P[c])) for b in bs) for c in range(s.n) if c not in t]
            # exists u in R^2 with u.n>0 for all n : try the open cone: all n in an open half plane
            cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
            good=any(all(cr(m,n)>0 or (cr(m,n)==0 and m[0]*n[0]+m[1]*n[1]>0) for n in N) for m in N)
            if good and all(n!=(0,0) for n in N): out.add(tuple(sorted(t)))
        return out
