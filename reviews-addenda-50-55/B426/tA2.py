# runs the removal order of the proof of Theorem A(2) with the repairs, step by step, in K0; plus Lemma 2.1
from base import *
import sys
from fractions import Fraction as F
def cone(L,ap): return (ap,) in L and all(tuple(sorted(set(s)|{ap})) in L for s in L)
def rem(S,v): return {s for s in S if v not in s}
def path(L):
    return contr(L) and max(map(len,L))<=2 and all(sum(1 for s in L if len(s)==2 and x in s)<=2 for (x,) in [s for s in L if len(s)==1])
rep={'a_j0':0,'bN_stays':0,'joined_b':0}
def chk(L,msg):
    if not contr(L): print('FAIL',msg); sys.exit()
for m in range(2,int(sys.argv[1])+1):
    N,X,T0,T1,tk,mem,sq,B=Kst(m); S0=faces(T0); S1=faces(T1); seen=set(); steps=0
    a=lambda i:('a',i); b=lambda i:('b',i); c=lambda i:('c',i)
    fr=[F(1,5),F(2,5),F(3,5),F(4,5),F(1)]
    R=[F(x)-6*N for x in (0,)]+[F(i)+f for i in range(-N,2*N+2) for f in fr]+[F(9*N)]
    for p in R:
        for q in R:
            i=len([x for x in range(1,N+1) if x<p]); j=len([x for x in range(1,N+1) if x<q])
            W=frozenset([a(x) for x in range(1,i+1)]+[b(x) for x in range(1,j+1)]+[c(k) for k in range(m+1) if 4*k+F(3,2)<p+q])
            if not W or W in seen: continue
            seen.add(W); S=ind(S0,W); chk(S,('claim',W)); cs=lambda:[k for k in range(m+1) if (c(k),) in S]
            # linking hypothesis
            for k in range(m):
                Z=W&(set(tk[k])|{c(k),c(k+1)}); assert Z!=set(tk[k]) and Z!={c(k),c(k+1)}
            assert contr(ind(S1,W))
            if i==0 or j==0:
                if i==j==0: rep['a_j0']+=1; assert W=={c(0)}; continue
                for k in cs(): assert path(link(S,c(k)));S=rem(S,c(k));steps+=1
                assert path(S); continue
            for (I,J) in ((i,j),(j,i)):
                if I==N:
                    for k in cs():
                        if 4*k>=N+J: assert path(link(S,c(k))); S=rem(S,c(k)); steps+=1
            for k in cs(): assert 4*k<=i+j and (4*k<i+j or (i<N and j<N))
            I,J=i,j; swapped=False
            while True:
                for k in cs():
                    if 4*k==I+J: assert path(link(S,c(k))); S=rem(S,c(k)); steps+=1
                    elif 4*k+1==I+J: chk(link(S,c(k)),'d'); S=rem(S,c(k)); steps+=1
                assert cs()==[k for k in range(m+1) if 4*k+2<=I+J]
                a_,b_=(a,b)
                if I>=2: x,A_,B_,JJ=I,a,b,J
                elif J>=2: x,A_,B_,JJ=J,b,a,I
                else: break
                L=link(S,A_(x)); chk(L,'e')
                if x<=2*m:
                    M=L
                    for y in range(2,min(JJ,2*m)+1):
                        if (x+y)%4==0 and (B_(y),) in M:
                            assert path(link(M,B_(y))); M=rem(M,B_(y)); steps+=1
                    if (x+1)%4==0 and (B_(1),) in M:
                        assert path(link(M,B_(1))); M=rem(M,B_(1)); steps+=1
                    if (x+N)%4==0 and (B_(N),) in M: rep['bN_stays']+=1
                    assert cone(M,A_(x-1)),(x,JJ,M)
                    ys=[y for y in range(1,JJ+1) if (B_(y),) in M]
                    if any(tuple(sorted((B_(y),B_(y+1)))) in M for y in ys): rep['joined_b']+=1
                else:
                    M=L
                    for y in range(JJ,0,-1): assert path(link(M,B_(y))),(y,); M=rem(M,B_(y)); steps+=1
                    assert cone(M,A_(2*m))
                S=rem(S,A_(x)); steps+=1
                if I>=2: I-=1
                else: J-=1
            assert S==faces([(a(1),b(1),c(0))])
    print('m',m,'sets W',len(seen),'steps',steps,rep,flush=True)
# Lemma 2.1, m=2: all 2^14 sets
N,X,T0,T1,tk,mem,sq,B=Kst(2); S0=faces(T0); S1=faces(T1); bad=ex=diff=0
def red(S): 
    b=list(betti2(S))+[0]*4; return tuple(b[:4])
for z in range(1,2**14):
    W={X[i] for i in range(14) if z>>i&1}
    exc=any(W&(set(t)|{('c',k),('c',k+1)}) in (set(t),{('c',k),('c',k+1)}) for k,t in enumerate(tk))
    e=red(ind(S0,W))==red(ind(S1,W))
    if exc: ex+=1; diff+=not e
    else: bad+=not e
print('Lemma 2.1 m=2: violations',bad,'exceptional',ex,'of which different',diff)
