"""B4: fully independent exact check of the (P2) counterexample."""
import sys, json, random, itertools; sys.path.insert(0,'/home/claude/review80/rev')
from rq import det4, sg, dot, neg, add, sc, lk, Deg, cross3
d=json.load(open('/home/claude/review80/code/P2_violation_n18_pages.json'))
H=[tuple(v) for v in d['H']]; Q=[tuple(v) for v in d['pages_q']]; n=len(H)
def V(i): return H[i%n]
def D(k,y): return det4(V(k),Q[k],V(k+1),y)
# genericity
g=dict(vminor0=0, Dzero=0, tzero=0, abzero=0, qminor0=0)
for c in itertools.combinations(range(n),4):
    if det4(*[H[i] for i in c])==0: g['vminor0']+=1
for k in range(n):
    for l in range(n):
        if l%n in (k%n,(k+1)%n): continue
        if D(k,V(l))==0: g['Dzero']+=1
# minors with q's: any 4 of vertices+apexes
pts=H+Q
cnt=0
for c in itertools.combinations(range(2*n),4):
    if det4(*[pts[i] for i in c])==0: g['qminor0']+=1
def coords(k,c):
    # c = al v_k + be v_{k+1} + t q_k ; use X = random generic
    X=(3,-7,11,5)
    den=det4(V(k),V(k+1),Q[k],X)
    al=det4(c,V(k+1),Q[k],X); be=det4(V(k),c,Q[k],X); t=det4(V(k),V(k+1),c,X)
    return sg(al)*sg(den), sg(be)*sg(den), sg(t)*sg(den)
P=[0]*n; psi=[0]*n; sigma_unused=None
for k in range(n):
    for l in range(n):
        if l%n in ((k-1)%n,k%n,(k+1)%n): continue
        dl,dl1=D(k,V(l)),D(k,V(l+1))
        if dl*dl1<0:
            c=add(sc(abs(dl1),V(l)),sc(abs(dl),V(l+1)))
            a,b,t=coords(k,c)
            if 0 in (a,b,t): g['tzero']+=1
            eps=sg(det4(V(k),V(k+1),V(l),V(l+1)))
            if eps==+1 and t>0: P[k]+=1
a=[sg(D(k,V(k-1))) for k in range(n)]; b=[sg(D(k,V(k+2))) for k in range(n)]
taum=sum(1 for k in range(n) if a[k]>0 and b[k]<0); taup=sum(1 for k in range(n) if a[k]<0 and b[k]>0)
# coherence by ray definition
X=(3,-7,11,5)
inc=[]; crit=[]
for k in range(n):
    Nk=cross3(V(k),Q[k],V(k+1)); Nm=cross3(V(k-1),Q[(k-1)%n],V(k))
    gk=cross3(Nk,Nm,V(k))       # point of G_k orthogonal-ish to v_k: in S_k, S_{k-1}, and det(...,v_k) -> g.v_k=0? (g = vector with x.Nk=x.Nm=x.vk... )
    # check gk in both spheres
    assert dot(gk,Nk)==0 and dot(gk,Nm)==0
    t1=sg(det4(V(k),V(k+1),gk,X))*sg(det4(V(k),V(k+1),Q[k],X))
    t2=sg(det4(V(k-1),V(k),gk,X))*sg(det4(V(k-1),V(k),Q[(k-1)%n],X))
    if t1==0 or t2==0: raise Deg
    coh = (t1==t2); inc.append(not coh); crit.append(coh == (b[(k-1)%n]==a[k]))
m=sum(inc)
# x with independent perturbation, several perturbations and apexes
xs=set()
for s in range(4):
    r=random.Random(100+s); M=10**12
    K=[tuple(-M*x+r.randint(-10**6,10**6) for x in v) for v in H]
    p=tuple(r.randint(-10**9,10**9) for _ in range(4))
    xs.add(lk(H,K,p))
word=' '.join(('+' if a[k]>0 else '-')+('+' if b[k]>0 else '-') for k in range(n))
print('genericity', g)
print('x values', xs, 'file x', d['x'])
print('P', P, 'sumP', sum(P)); print('tau-',taum,'tau+',taup,'m',m,'incoherent at',[k for k in range(n) if inc[k]])
print('criterion b_{k-1}=a_k <=> coherent:', all(crit))
print('word', word)
x=list(xs)[0]; print('x - sumP - tau- - m =', x-sum(P)-taum-m)
