# exact enumeration of the four estimates of Theorem A for K=2, small N, arbitrary kappa and scales
import random
from fractions import Fraction as Fr
from itertools import product
from math import floor
rng=random.Random(5)
worst=dict(a=0,b=0,c=0,d=0); allp=0; runs=0; endok=0; ends=0; act=dict(a=0,b=0,c=0,d=0)
K=2
for run in range(40):
    N=16; Ln=rng.choice([8,16]); Lj=rng.choice([1,2]); m=1; kap=rng.choice([Fr(1,4),Fr(1,8),Fr(1,3)])
    # t: injective on rows and columns: a latin square with permuted rows/columns/symbols, entries deleted, structured or random
    r,c,s=[rng.sample(range(N),N) if rng.random()<.6 else list(range(N)) for _ in range(3)]
    dens=rng.choice([.3,.6,.9,1]); g=rng.random()<.5
    G={(p,q):s[(r[p]+c[q])%N if g else r[p]^c[q]] for p in range(N) for q in range(N) if rng.random()<dens}
    H={('p',p):{t for (a,b),t in G.items() if a==p} for p in range(N)}; H|={('q',q):{t for (a,b),t in G.items() if b==q} for q in range(N)}
    f=lambda x,k,L:Fr(sum(1 for t in H[x] if t//L==k),L)
    nI,nJ=N//Ln,N//Lj; d1=Fr(Lj,N); R=Ln//Lj
    fi={(x,k):f(x,k,Ln) for x in H for k in range(nI)}; fj={(x,k):f(x,k,Lj) for x in H for k in range(nJ)}
    gain={w:sum((fj[x,j]-fi[x,j*Lj//Ln])**2 for x in H if x[0]==w for j in range(nJ))/(N*nJ) for w in 'pq'}
    E=lambda F,n,w:sum(v*v for (x,k),v in F.items() if x[0]==w)/Fr(N*n)
    for w in 'pq': assert E(fj,nJ,w)-E(fi,nI,w)==gain[w]        # Pythagoras
    cell=lambda x:tuple(floor(fi[x,k]/kap) for k in range(nI))
    CP={};CQ={}
    for p in range(N): CP.setdefault(cell(('p',p)),[]).append(p); CQ.setdefault(cell(('q',p)),[]).append(p)
    nc=max(len(CP),len(CQ)); assert nc<=(1+1/kap)**nI
    pr=dict(a=Fr(0),b=Fr(0),c=Fr(0),d=Fr(0)); full=Fr(0)
    for C in CP.values():
      for D in CQ.values():
        w=Fr(len(C)*len(D),N*N)/(len(C)**K*len(D)**K)
        for ps in product(C,repeat=K):
          for qs in product(D,repeat=K):
            if any((p,q) not in G for p in ps for q in qs): continue
            full+=w; T={(i,j):G[ps[i],qs[j]] for i in range(K) for j in range(K)}
            bad=dict(a=False,b=False,c=False,d=False); X=[('p',p) for p in ps]+[('q',q) for q in qs]
            for (i,j),t in T.items():
                I=t//Ln; J=t//Lj; A=fi[('p',ps[i]),I]<3*kap or fi[('q',qs[j]),I]<3*kap
                pos=J-I*R; B=pos<m or pos>=R-m
                bad['a']|=A; bad['b']|=B
                if not A and not B: bad['c']|=any(fj[x,J+k]==0 for x in X for k in (-1,1))
            v=list(T.values()); bad['d']=any(abs(v[x]//Lj-v[y]//Lj)<=m for x in range(4) for y in range(x))
            for k in pr: pr[k]+=w*bad[k]
            if not any(bad.values()):
                ends+=1; Js=sorted(t//Lj for t in v)
                gaps=[range(Js[0]-m,Js[0])]+[range(Js[x]+1,Js[x]+1+m) for x in range(3)]+[range(Js[3]+1,Js[3]+1+m)]
                assert len(set(v))==4 and all(g.start>=0 and g.stop<=nJ for g in gaps) and all(gaps[x+1].stop<=Js[x+1] for x in range(3)) and len(set(ps))==K==len(set(qs))
                assert all(fj[x,j]>0 for x in X for g in gaps for j in g)
    beta=Fr(len(G),N*N)**(K*K); assert full>=beta
    bound=dict(a=6*kap*K*K,b=Fr(K*K*2*m,R),c=K*K*2*m*K*(gain['p']+gain['q'])/(4*kap**2),d=Fr(K**4,2)*(2*m+1)*d1*nc)
    for k in pr:
        assert pr[k]<=bound[k],(k,pr,bound); worst[k]=max(worst[k],float(pr[k]/bound[k]) if bound[k] else 0); act[k]+=pr[k]>0
    runs+=1
print('structures',runs,'largest ratio probability/bound',worst,'nonzero in',act,'good samples whose conclusion was checked',ends)
# constants of the sum
import sympy as sp
b,K,m=sp.symbols('b K m',positive=True); ka=b/(24*K**2); s=4*K**3*m/(ka**2*b)
print('a',sp.simplify(6*ka*K**2),' c',sp.simplify(K**3*m/(ka**2*s)),' b',sp.simplify(K**2*2*m*b/(16*m*K**2)),' d',sp.simplify(K**4/2*(2*m+1)*b/(2*K**4*(2*m+1))))
