"""C7: dissection numbers on P2_coherent_violation_n24 (own code)."""
import sys, json, random; sys.path.insert(0,'/home/claude/review83/rev')
from mylib import *
from c6 import solve3
d=json.load(open('/home/claude/review83/a47/data/P2_coherent_violation_n24.json'))
H=[tuple(p) for p in d['H']]; Q=[tuple(p) for p in d['pages_q']]; n=len(H); V=lambda i:H[i%n]
x=xH(H); SP=sum(Pk(H,k,Q[k]) for k in range(n))
A=[ab(H,k,Q[k]) for k in range(n)]
tm=sum(1 for a in A if a==(1,-1)); tp=sum(1 for a in A if a==(-1,1)); inc=sum(A[(k-1)%n][1]!=A[k][0] for k in range(n))
print('x',x,'sumP',SP,'tau-',tm,'tau+',tp,'incoherent (criterion b_{k-1}!=a_k)',inc)
N=[tuple(D4(V(k),Q[k],V(k+1),e) for e in E) for k in range(n)]
g=[]
for k in range(n):
    gk=tuple(D4(N[(k-1)%n],N[k],N[(k+1)%n],e) for e in E)
    assert all(sum(a*b for a,b in zip(N[j%n],gk))==0 for j in (k-1,k,k+1))
    side=sgn(D4(V(k),V(k+1),gk,YREF))*sgn(D4(V(k),V(k+1),Q[k],YREF))
    g.append(gk if side>0 else tuple(-c for c in gk))
# sigma_k(-g_k): eps-sum of crossings in Theta_k = cone(-v_k,-v_{k+1},g_k)
sig=0
for k in range(n):
    for (l,side,eps,iota,c) in crossings(H,k,Q[k]):
        a_,b_,c_=solve3(c,tuple(-t for t in V(k)),tuple(-t for t in V(k+1)),g[k])
        if a_>0 and b_>0 and c_>0: sig+=eps
M=10**9
Hs=[tuple(M*c for c in v) for v in H]
Hp=[tuple(M*c+a+b for c,a,b in zip(V(k),V(k-1),V(k+1))) for k in range(n)]
r=random.Random(3); p=tuple(r.randint(-10**15,10**15) for _ in range(4)); p2=tuple(r.randint(-10**15,10**15) for _ in range(4))
K=perturbed_antipode(H,9,M)
print("x via pushoff lk(H',-H) =",lk(K,Hp,p))
lkHHp=lk(Hs,Hp,p); lkHHp2=lk(Hs,Hp,p2)
# W_g: short arcs g_{k-1} -> g_k ; check coherent so arcs are short arcs along G_k
Wg=[tuple(M*c for c in gk) for gk in g]
lkW=lk(Wg,Hp,p); lkW2=lk(Wg,Hp,p2)
I=0
for k in range(n):
    for j in range(n):
        I+=arc_tri(Hp[j],Hp[(j+1)%n],Hs[k],Hs[(k+1)%n],Wg[k])
print('sum sigma_k(-g_k) =',sig,"lk(H',W_g) =",lkW,lkW2,"lk(H,H') =",lkHHp,lkHHp2,"sum I(H',Theta*_k) =",I)
print('identity x = sum sigma + lk(H\',W_g):',x==sig+lkW,'; lk(H\',H) - sum I = lk(H\',W_g):',lkHHp-I==lkW)
