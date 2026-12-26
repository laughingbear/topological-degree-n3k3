"""all broken parity rules (levels 1..3) and pattern rules of a real example, named corners only"""
import sys,re,json
from direct import *
rng=np.random.default_rng(0)
for l in open(sys.argv[1]):
    if not l.startswith('REAL'): continue
    g1=re.search(r'\(ring\.\.,p,q\) (\[.*?\]) X= (\[\[.*?\]\]) W\(named\)= (\[\[.*\]\])',l)
    M,X,Wn=[json.loads(g1.group(j)) for j in (1,2,3)];X=np.array(X);V=len(X);F=neigh(X)
    W=rng.normal(size=(V,4))
    for a,b in zip(M,Wn): W[a]=b
    s=Star(X,W,F,M[-2],M[-1]);nm={c:('pq'[i-len(M)+2] if i>=len(M)-2 else i) for i,c in enumerate(M)}
    print('pattern',l.split()[3],'V',V)
    for T in I.combinations(M,4):
        for B in s.beyond(T):
            if set(B)<=set(M) and len(B)<=4:
                for v in B:
                    L=s.lam(tuple([v]+list(T)));e=sum(x>0 for x in L)
                    if e%2==0 or (len(B)==1 and not(e==5 or (e==1 and L[0]<0))): print('   T',[nm[c] for c in T],'beyond',[nm[c] for c in B],'v',nm[v],'positive signs',e)
        T_=frozenset(T)
        if T_ in s.FS:
            x=[y for y in range(V) if y not in T_][0]
            if s.g(*T,x)*s.chi(*T)<0: print('   negative surface',[nm[c] for c in T])
