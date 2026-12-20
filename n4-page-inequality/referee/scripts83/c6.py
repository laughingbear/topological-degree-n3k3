"""C6: own evaluation of 2*phi_k + c_k; compare with p602/lamx.py tip_best; dense sampling of pages inside cells."""
import sys, json, random, time; sys.path.insert(0,'/home/claude/review83/rev')
from mylib import *
from fractions import Fraction as F
CC={(-1,-1):1,(1,1):1,(-1,1):0,(1,-1):2}
def solve3(c, x, y, z):
    """c = A x + B y + C z exactly (all in a 3-space)."""
    for rows in [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]:
        M=[[x[i],y[i],z[i]] for i in rows]
        det=lambda M:(M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
        d=det(M)
        if d==0: continue
        cc=[c[i] for i in rows]; sol=[]
        for j in range(3):
            Mj=[row[:] for row in M]
            for t in range(3): Mj[t][j]=cc[t]
            sol.append(F(det(Mj),d))
        assert all(sol[0]*x[i]+sol[1]*y[i]+sol[2]*z[i]==c[i] for i in range(4))
        return sol
    raise Degenerate
def phi_def(H,k,q):
    """phi_k(q) from the definition: N^-(S\\W)+N^+(W), with W=-triangle(v_k,v_{k+1},q)."""
    n=len(H); vk,vk1=H[k],H[(k+1)%n]; val=0
    for (l,side,eps,iota,c) in crossings(H,k,q):
        A,B,C=solve3(c,vk,vk1,q); inW=(A<0 and B<0 and C<0)
        val+= (iota>0) if inW else (iota<0)
    return val
def best_on_page(H,k,w,check=False):
    """exact min over apexes q in S_w^+ of 2phi+c (c from the page), with an explicit minimising apex."""
    n=len(H); vk,vk1=H[k],H[(k+1)%n]
    a,b=ab(H,k,w); P=0; pts=[]
    for (l,side,eps,iota,c) in crossings(H,k,w):
        if side>0: P+= iota<0
        else:
            A,B,T=solve3(c,vk,vk1,w); pts.append((A/T,B/T,iota))
    As=sorted(set(p[0] for p in pts)); Bs=sorted(set(p[1] for p in pts))
    cand=[(None,None)]+[(ca,cb) for ca in As for cb in Bs]
    best=None
    for ca,cb in cand:
        v=sum(((io>0) if (ca is not None and A>=ca and B>=cb) else (io<0)) for (A,B,io) in pts)
        if best is None or v<best[0]: best=(v,ca,cb)
    tot=2*P+CC[(a,b)]+2*best[0]
    if check:   # build explicit apex and evaluate from definition
        v,ca,cb=best
        if ca is None: aa,bb=F(10**30),F(10**30)
        else:
            gap=min([abs(x-y) for x in As+Bs for y in As+Bs if x!=y]+[F(1)])/4
            aa,bb=ca-gap,cb-gap
        den=aa.denominator*bb.denominator
        q=tuple(int(aa*den)*x+int(bb*den)*y+den*z for x,y,z in zip(vk,vk1,w))
        assert ab(H,k,q)==(a,b)
        assert 2*phi_def(H,k,q)+CC[ab(H,k,q)]==tot, 'explicit apex mismatch'
    return tot
def dense_pages(H,k,K):
    """K page points strictly inside each cell (convex combos of the cell's boundary directions)."""
    n=len(H); vk,vk1=H[k],H[(k+1)%n]
    for (ia,ib) in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
        if D4(vk,vk1,E[ia],E[ib])!=0: break
    Ea,Eb=E[ia],E[ib]; dirs=[]
    import functools
    for l in range(n):
        if l in (k,(k+1)%n): continue
        ga=D4(vk,Ea,vk1,H[l]); gb=D4(vk,Eb,vk1,H[l]); dirs+=[(gb,-ga),(-gb,ga)]
    dirs.sort(key=functools.cmp_to_key(lambda u,v:-1 if ang_lt(u,v) else (1 if ang_lt(v,u) else 0)))
    out=[]
    for i in range(len(dirs)):
        u,v=dirs[i],dirs[(i+1)%len(dirs)]; cell=[]
        for j in range(1,K+1):
            s,t=j*u[0]+(K+1-j)*v[0], j*u[1]+(K+1-j)*v[1]
            cell.append(tuple(s*x+t*y for x,y in zip(Ea,Eb)))
        out.append(cell)
    return out
if __name__=='__main__':
    sys.path.insert(0,'/home/claude/review83/p602'); sys.path.insert(0,'/home/claude/review83/a47/code/lib')
    import lamx
    K=int(sys.argv[2]); files=sys.argv[3:]
    for f in files:
        H=[tuple(p) for p in json.load(open(f))['H']]
        x=xH(H)
        if x<0: H=[(-p[0],p[1],p[2],p[3]) for p in H]; x=-x
        n=len(H); t=time.time()
        theirs=[lamx.tip_best(H,k) for k in range(n)]
        rep=[min(best_on_page(H,k,w,check=(sys.argv[1]=='check')) for w in tip_pages(H,k)) for k in range(n)]
        dense=[min(best_on_page(H,k,w) for cell in dense_pages(H,k,K) for w in cell) for k in range(n)] if K>0 else rep
        print(f.split('/')[-1],'n',n,'x',x,'2Lam theirs',2*x-sum(theirs),'2Lam own reps',2*x-sum(rep),'2Lam dense(K=%d)'%K,2*x-sum(dense),
              'tips where dense<theirs:',[(k,theirs[k],dense[k]) for k in range(n) if dense[k]<theirs[k]], 't=%.0fs'%(time.time()-t),flush=True)
