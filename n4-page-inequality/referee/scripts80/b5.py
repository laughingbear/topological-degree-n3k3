import sys, json, random; sys.path.insert(0,'/home/claude/review80/rev')
from rq import det4, sg, dot, add, sc, neg, lk, Deg, cross3, edge_tri, chain_int
d=json.load(open('/home/claude/review80/code/P2_violation_n18_pages.json'))
H=[tuple(v) for v in d['H']]; Q=[tuple(v) for v in d['pages_q']]; n=len(H); V=lambda i:H[i%n]; X=(3,-7,11,5)
def sigma(k,o):
    T=(neg(V(k)),neg(V(k+1)),neg(o)); s=0
    for l in range(n):
        if l in ((k-1)%n,k,(k+1)%n): continue
        if edge_tri(V(l),V(l+1),*T): s+=sg(det4(V(k),V(k+1),V(l),V(l+1)))
    return s
rng=random.Random(4)
for t in range(3):
    o=tuple(rng.randint(-10**6,10**6) for _ in range(4)); print('common apex sum sigma =',sum(sigma(k,o) for k in range(n)))
# per-tip table: S+ iota+, S+ iota-, S- iota+, S- iota-
tot=[0,0,0,0]
for k in range(n):
    den=sg(det4(V(k),V(k+1),Q[k],X)); row=[0,0,0,0]
    D=lambda y: det4(V(k),Q[k],V(k+1),y)
    for l in range(n):
        if l in ((k-1)%n,k,(k+1)%n): continue
        d0,d1=D(V(l)),D(V(l+1))
        if d0*d1<0:
            c=add(sc(abs(d1),V(l)),sc(abs(d0),V(l+1))); t=sg(det4(V(k),V(k+1),c,X))*den; iota=sg(d1)
            row[(0 if t>0 else 2)+(0 if iota>0 else 1)]+=1
    tot=[a+b for a,b in zip(tot,row)]
print('totals [S+i+, S+i-, S-i+, S-i-]', tot)
N=[cross3(V(k),Q[k],V(k+1)) for k in range(n)]
g=[]
for k in range(n):
    gk=cross3(N[(k-1)%n],N[k],N[(k+1)%n]); t=sg(det4(V(k),V(k+1),gk,X))*sg(det4(V(k),V(k+1),Q[k],X)); g.append(gk if t>0 else neg(gk))
M=10**9; Hp=[tuple(M*a+b+c for a,b,c in zip(V(k),V(k-1),V(k+1))) for k in range(n)]
p=(123457,-98765,55555,-31313)
Y1,Y2=(1,5,-2,3),(-4,1,6,2)
inc=[sg(det4(V(k),g[(k-1)%n],Y1,Y2))!=sg(det4(V(k),g[k],Y1,Y2)) for k in range(n)]
W=lambda s:[pt for k in range(n) for pt in ([sc(s,V(k))] if inc[k] else [])+[g[k]]]
K=[tuple(-10**12*c+rng.randint(-10**6,10**6) for c in v) for v in H]; x=lk(H,K,p)
sig=sum(sigma(k,neg(g[k])) for k in range(n))
Am=lk(Hp,W(-1),p); Ap=lk(Hp,W(1),p); G0=[lk(Hp,[neg(V(k)),g[k],V(k),neg(g[k])],p) for k in range(n) if inc[k]]
SL=lk(Hp,H,p); B=sum(chain_int(Hp,[(V(k),V(k+1),g[k])]) for k in range(n))
print('x',x,'incoherent',[k for k in range(n) if inc[k]],'A-=lk(H\',Wg-)',Am,'x-sum sigma(-g)',x-sig,'A+=lk(H\',Wg+)',Ap,'SL-B',SL-B,'lk(H\',G_k0)',G0,'s=SP-sum sigma',5-sig)
