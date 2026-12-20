"""C4: direct count of near crossings in explicit small-delta cables vs the first-order rules."""
import sys, random; sys.path.insert(0,'/home/claude/review83/rev')
from mylib import *
def run(seed, n, m, L=10**10, R=10**6, verbose=False):
    r=random.Random(seed)
    H=[tuple(r.randint(-R,R) for _ in range(4)) for _ in range(n)]
    u=[tuple(r.randint(-R,R) for _ in range(4)) for _ in range(n)]
    q=[tuple(r.randint(-R,R) for _ in range(4)) for _ in range(n)]
    V=lambda i:H[i%n]; U=lambda i:u[i%n]
    N=n*m
    Hm=[tuple(L*c+j*d for c,d in zip(H[k],u[k])) for j in range(m) for k in range(n)]
    orig=lambda e:(e%n)                    # original index of cable vertex/edge
    off=lambda v:(v//n)                    # strand offset of cable vertex
    Dk=lambda k,y: D4(V(k),q[k%n],V(k+1),y)
    Tk=lambda k,y: D4(V(k-1),V(k),V(k+1),y)
    stats={'A':[0,0],'B':[0,0],'C':[0,0],'Cx':[0,0],'far':[0,0]}
    for e in range(N):
        k=orig(e); i0=off(e); i1=off((e+1)%N)
        Qe=tuple(L*c for c in q[k])
        a=sgn(Dk(k,V(k-1))); b=sgn(Dk(k,V(k+2)))
        obs={}
        for (l,side,eps,iota,c) in crossings(Hm,e,Qe): obs[l]=(side,eps,iota)
        # far crossings of original
        of={}
        for (l,side,eps,iota,c) in crossings(H,k,q[k]): of[l]=(side,eps,iota)
        for f in range(N):
            if f in ((e-1)%N,e,(e+1)%N): continue
            l=orig(f); j0=off(f); j1=off((f+1)%N)
            if l==(k-1)%n:
                cat='A'; s=j1-i0; cr=sgn(s*Dk(k,U(k)))!=a
                pred=(None,sgn(s*Tk(k,U(k))),-a) if cr else None
                if cr: pred=(pred[1]*a,pred[1],pred[2])
            elif l==(k+1)%n:
                cat='B'; s=j0-i1; cr=sgn(s*Dk(k,U(k+1)))!=b
                if cr:
                    ep=-sgn(s*Tk(k+1,U(k+1))); pred=(-ep*b,ep,b)
                else: pred=None
            elif l==k:
                s0=j0-i0; s1=j1-i1; cat='C' if s0==s1 else 'Cx'
                cr=sgn(s0*Dk(k,U(k)))!=sgn(s1*Dk(k,U(k+1)))
                pred=(None,sgn(s0*s1*D4(V(k),V(k+1),U(k),U(k+1))),sgn(s1*Dk(k,U(k+1)))) if cr else None
            else:
                cat='far'; pred=of.get(l)
            o=obs.get(f)
            if pred is not None and pred[0] is None and o is not None: pred=(o[0],pred[1],pred[2])  # side not predicted for C
            stats[cat][0]+=1; stats[cat][1]+= (o==pred)
            if o!=pred and verbose: print('MISMATCH',cat,e,f,o,pred)
    return stats
tot={}
for seed in range(int(sys.argv[1]),int(sys.argv[2])):
    n=random.Random(seed).choice([5,6,7,8]); m=random.Random(seed+1000).choice([2,3,4])
    try: st=run(seed,n,m)
    except Degenerate: print('deg',seed); continue
    for kk,v in st.items(): tot.setdefault(kk,[0,0]); tot[kk][0]+=v[0]; tot[kk][1]+=v[1]
print('pairs tested / agreeing (crossing existence, side, eps, iota):',tot)
