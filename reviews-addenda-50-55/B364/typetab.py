import re,sys
from itertools import product,combinations,permutations
sys.setrecursionlimit(100000)
s=open('/home/claude/lean707/proj/BelowSixth/TypT.lean').read()
l=[x for x in s.split('\n') if x.startswith('def TyT ')][0].split(':=')[1]
tok=re.findall(r'\.node|\.nil|0x[0-9a-fA-F]+|\d+',l);pos=0
def P():
    global pos
    t=tok[pos];pos+=1
    if t=='.nil': return None
    a=int(tok[pos],0);pos+=1
    L=P();R=P();return (a,L,R)
T=P();assert pos==len(tok)
def get(t,i):
    while t:
        if i<=1: return t[0]
        t=t[1] if i%2==0 else t[2]; i//=2
    return 0
def sgnperm(xs):
    r=1
    for i in range(len(xs)):
        for j in range(i): 
            if xs[j]>xs[i]: r=-r
    return r
p,q,a,b,c,d=range(6)
def g(F,x): return sgnperm(list(F)+[x])   # all sorted five-sets positive (the frame Fm, omega=1)
subs=list(combinations(range(6),4))
def lam(chi,F,x): # sign of face F of simplex F+x
    F=tuple(sorted(F));return g(F,x)*chi[F]
# relations V
rel=[]
for A in combinations(range(6),2):
    u,v,w,z=[x for x in range(6) if x not in A]
    def tr(y): return tuple(sorted(y)),sgnperm(y)
    rel.append([(tr(A+(u,v)),tr(A+(w,z)),1),(tr(A+(u,w)),tr(A+(v,z)),-1),(tr(A+(u,z)),tr(A+(v,w)),1)])
def okV(chi):
    for R in rel:
        v={s*chi[x[0]]*x[1]*chi[y[0]]*y[1] for x,y,s in R}
        if len(v)==1: return False
    return True
faces=[(a,b,c),(a,c,d),(a,b,d),(b,c,d)]
sidesOf=[((a,c),(a,b),(b,c)),((a,c),(c,d),(d,a)),((b,d),(d,a),(a,b)),((b,d),(b,c),(c,d))]
# enumerate all chi satisfying V and odd at p and q
from collections import defaultdict
allowed=defaultdict(set); ntypes=0; bad=0; exc=0; diff=[]
good=[]
for bits in product((1,-1),repeat=15):
    chi=dict(zip(subs,bits))
    S=(a,b,c,d)
    ok=True
    for e in (p,q):
        five=sorted(S+(e,))
        n=sum(lam(chi,[y for y in five if y!=x],x)>0 for x in five)
        if n%2==0: ok=False;break
    if ok and okV(chi): good.append(chi)
print('sign choices obeying V and odd at both ends',len(good))
data=[]
for chi in good:
    e=[lam(chi,(p,q,a,b),c)>0,lam(chi,(p,q,b,c),a)>0,lam(chi,(p,q,c,d),a)>0,lam(chi,(p,q,d,a),b)>0]
    ac=lam(chi,(p,q,a,c),b)>0;bd=lam(chi,(p,q,b,d),a)>0
    w=[2*(lam(chi,(p,)+f,q)>0)+(lam(chi,(q,)+f,p)>0) for f in faces]
    # kind of each face as a clean triangle: own end q for faces 0,1; p for 2,3
    k=[]
    for i,f in enumerate(faces):
        own=q if i<2 else p
        F=sorted((p,q)+f);pos=[x for x in F if lam(chi,[y for y in F if y!=x],x)>0]
        cl=len(pos)==5 or (len(pos)==1 and pos[0]!=own)
        hid=lam(chi,(own,)+f,p+q-own)>0
        k.append((cl,hid))
    data.append((e,ac,bd,w,k))
n=0
for e0,e1,e2,e3,ac,bd,g0,g1,g2,g3 in product(range(3),range(3),range(3),range(3),(1,0),(1,0),range(3),range(3),range(3),range(3)):
    E=(e0,e1,e2,e3);G=(g0,g1,g2,g3)
    neg=lambda x:x==1
    ng=[(not ac,neg(e0),neg(e1)),(ac,neg(e2),neg(e3)),(not bd,neg(e3),neg(e0)),(bd,neg(e1),neg(e2))]
    ng=[sum(map(bool,t)) for t in ng]
    if any(G[i] and (ng[i]==1 or (ng[i]==2 and G[i]==2)) for i in range(4)): continue
    fs=[(0,2),(0,3),(1,3),(1,2)]
    if any(E[i] and all(G[f] for f in fs[i]) for i in range(4)): continue
    n+=1
    W=0
    for e,sac,sbd,w,k in data:
        if sac!=bool(ac) or sbd!=bool(bd): continue
        if any(e[i]!=(E[i]!=1) for i in range(4)): continue
        if any(G[i] and not k[i][0] for i in range(4)): continue
        if any(G[i]==2 and not k[i][1] for i in range(4)): continue
        W|=1<<sum((0 if G[i] else w[i])*4**i for i in range(4))
    key=e0
    for x,m in ((e1,3),(e2,3),(e3,3),(ac,2),(bd,2),(g0,3),(g1,3),(g2,3),(g3,3)): key=key*m+x
    t=get(T,key+1)
    if W==0: exc+=1
    if t!=W: diff.append((E,ac,bd,G,hex(t),hex(W)))
print('types',n,'without a word',exc,'masks different',len(diff),diff[:5])
def rep():
    from collections import Counter
    c=Counter();lean0=0
    for E,ac,bd,G,t,W in diff:
        t=int(t,16);W=int(W,16)
        c[('lean subset' if t&~W==0 else 'NOT subset', 'lean empty' if t==0 else 'lean nonempty','ring sides %d'%E.count(0),'border faces %d'%sum(g>0 for g in G))]+=1
    for k,v in sorted(c.items()): print(v,k)
    # total number of labels words
rep()
k=0
extra=0;less=0;exl=0
for E,ac,bd,G,t,W in diff:
    t=int(t,16);W=int(W,16);extra+=bin(t&~W).count('1');less+=bin(W&~t).count('1')
    if t&~W and k<6: k+=1;print(E,ac,bd,G,'lean',bin(t).count('1'),'mine',bin(W).count('1'),'common',bin(t&W).count('1'))
print('words only Lean allows',extra,'words only R3 allows',less)
def wl(m): return [tuple(i//4**j%4 for j in range(4)) for i in range(256) if m>>i&1]
z=[x for x in diff if x[0].count(0)==0][:2]
for E,ac,bd,G,t,W in z+[x for x in diff if x[0]==(0,0,0,1)][:1]:
    t=int(t,16);W=int(W,16);print(E,ac,bd,G,'lean only',wl(t&~W),'mine only',wl(W&~t),'common',wl(t&W))
tb=open('/home/claude/lean707/cert1/B401/table.bin','rb').read()
from collections import Counter
cc=Counter()
print('lean types with empty mask',sum(1 for x in [0]))
em=0;agreeB=Counter()
for e0,e1,e2,e3,ac,bd,g0,g1,g2,g3 in product((1,2),(1,2),(1,2),(1,2),(1,0),(1,0),range(3),range(3),range(3),range(3)):
    E=(e0,e1,e2,e3);G=(g0,g1,g2,g3)
    if any(E[i] and all(G[f] for f in [(0,2),(0,3),(1,3),(1,2)][i]) for i in range(4)): continue
    ngs=[(not ac,e0==1,e1==1),(ac,e2==1,e3==1),(not bd,e3==1,e0==1),(bd,e1==1,e2==1)]
    if any(G[i] and (sum(map(bool,ngs[i]))==1 or (sum(map(bool,ngs[i]))==2 and G[i]==2)) for i in range(4)): continue
    W=0
    for e,sac,sbd,w,k in data:
        if sac!=bool(ac) or sbd!=bool(bd) or any(e[i]!=(E[i]!=1) for i in range(4)): continue
        if any(G[i] and not k[i][0] for i in range(4)) or any(G[i]==2 and not k[i][1] for i in range(4)): continue
        W|=1<<sum((0 if G[i] else w[i])*4**i for i in range(4))
    key=0
    for x,m in ((e0,3),(e1,3),(e2,3),(e3,3),(ac,2),(bd,2),(g0,3),(g1,3),(g2,3),(g3,3)): key=key*m+x
    t=get(T,key+1)
    st=g0+3*g1+9*g3+27*g2   # B401 faces: abc,cda,bcd,dab
    B=0
    base=sum((E[i]!=1)<<i for i in range(4))|(ac<<4)|(bd<<5)
    for bits in range(256):
        idx=base
        for j,f in enumerate((0,1,3,2)):   # B401 face j is my face f
            idx|=((bits>>j)&1)<<(6+j); idx|=((bits>>(4+j))&1)<<(10+j)
        if tb[st*16384+idx]<3:
            word=0
            for j,f in enumerate((0,1,3,2)):
                A=(bits>>j)&1;Bb=(bits>>(4+j))&1
                if not G[f]: word+=(2*A+Bb)*4**f
            B|=1<<word
    agreeB[(B==W,B==t,'borders' if any(G) else 'no borders')]+=1
print('(B401=R3, B401=Lean, class):',dict(agreeB))
full=0
for x in product(range(3),range(3),range(3),range(3),(1,0),(1,0),range(3),range(3),range(3),range(3)):
    pass
print('total empty masks lean = 480 +',sum(1 for x in diff if int(x[4],16)==0),'-',sum(1 for x in diff if int(x[5],16)==0))
