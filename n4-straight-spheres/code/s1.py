# The corners A_i, B_j, C_k (coordinates: Pak, hexagon:2612.06757) and signed borders, whole numbers only
import sys, itertools
from collections import defaultdict
def det(M):
    M=[r[:] for r in M]; n=len(M); s=1; p=1
    for i in range(n-1):
        if M[i][i]==0:
            for r in range(i+1,n):
                if M[r][i]!=0: M[i],M[r]=M[r],M[i]; s=-s; break
            else: return 0
        for r in range(i+1,n):
            for c in range(i+1,n):
                M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//p
        p=M[i][i]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def build(m,M=1,Q=None):
    q=Q or 4*(M+m); sh=2*m+2
    X={}
    for i in range(-m-2,m+3): X[('A',i)]=[0,0,q**sh, q**(sh+2*i)]
    for j in range(1,m+1):
        X[('B',j)]=[1,-(M+j),0,q**(2*j-1)]
        X[('C',j)]=[1,M+j,q**(2*j),0]
    return X
def orient(X,t): return sg(det([X[v] for v in t]))
def border(tets):
    # tets: list of ordered 4-tuples, all positively turned; returns ordered triangles with multiplicity
    c={}
    for t in tets:
        for r in range(4):
            f=t[:r]+t[r+1:]
            if r%2: f=(f[1],f[0],f[2])
            # sort with sign
            l=list(f); s=1
            for a in range(3):
                for b in range(2-a):
                    if l[b]>l[b+1]: l[b],l[b+1]=l[b+1],l[b]; s=-s
            c.setdefault(tuple(l),[]).append(s)
    return c
def pos(X,t):
    o=orient(X,t); assert o!=0,t
    return t if o>0 else (t[1],t[0])+t[2:]
