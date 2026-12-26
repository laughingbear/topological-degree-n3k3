from lib import *
import glob
# 1. circles without crossing where triangles share a corner (random small examples)
rnd=random.Random(3)
for name,T in (('T1,T2 share a corner',[(0,1,2),(0,3,4),(5,6,7)]),('each two share a corner',[(0,1,2),(0,3,4),(1,3,5)]),('all three share one corner',[(0,1,2),(0,3,4),(0,5,6)])):
    n=max(max(t) for t in T)+1; free=circ=0; ex=None
    for _ in range(4000):
        X=[[rnd.randint(-9,9) for _ in range(4)] for _ in range(n)]
        if any(rank([X[i] for i in t])<3 for t in T): continue
        if any(exact_simplex(*pair_system(X,t,u)[:2])[0]=='P' for t,u in itertools.combinations(T,2)): continue
        free+=1; r=decide(*triple_system(X,T)); r2=exact_simplex(*triple_system(X,T[::-1])[:2]); assert r[0]==r2[0]
        if r[0]=='P': circ+=1; ex=ex or X
        if circ>=5 or free>=600: break
    print(name,': examples without crossing',free,', of these with a circle',circ,', first:',ex)
# 2. witness against a half-space, checked once more
for f in sorted(glob.glob('out_*.json')):
    o=json.load(open(f)); X=json.load(open('../grids/'+f[4:]))['corners']; lam=[F(x) for x in o['halfspace_cert']]
    assert min(lam)>=0 and sum(lam)>0 and len(lam)==len(X) and all(sum(l*x[k] for l,x in zip(lam,X))==0 for k in range(4))
    print(f[4:-5],'0 = positive combination of corners',{i:str(l) for i,l in enumerate(lam) if l} if len(o['halfspace_cert'][0])<200 else '')
# 3. seven 6x8 grids
G=[json.load(open('../grids/6x8-%d.json'%i)) for i in range(1,8)]
def named(g):
    B=sorted({t[1] for t in g['triangles']});C=sorted({t[2] for t in g['triangles']}); X=g['corners'];d={}
    for a,b,c in g['triangles']:
        j,k=B.index(b),C.index(c); d['a',j-k]=X[a]; d['b',j]=X[b]; d['c',k]=X[c]
    return d
D=[named(g) for g in G]; names=sorted(D[0]); assert all(sorted(d)==names for d in D)
rev={x:(x[0],{'a':-2-x[1],'b':5-x[1],'c':7-x[1]}[x[0]]) for x in names}
Q=list(itertools.combinations(names,4))
def signs(d,m): return [1 if det([d[m[x]] for x in q])>0 else -1 for q in Q]
I={x:x for x in names}; S=[(signs(d,I),signs(d,rev)) for d in D]
# all renamings that keep the set of triangles (any roles): by search
tr={frozenset([('a',j-k),('b',j),('c',k)]) for j in range(6) for k in range(8)}
pairs={frozenset(p):next(iter(t-set(p))) for t in tr for p in itertools.combinations(t,2)}
deg={x:sum(x in t for t in tr) for x in names}
order=[];  # each next name completes a triangle where possible
seen=set()
while len(order)<len(names):
    x=next((pairs[p] for p in pairs if p<=seen and pairs[p] not in seen),None)
    if x is None: x=max((y for y in names if y not in seen),key=lambda y:deg[y])
    order.append(x);seen.add(x)
autos=[]
def rec(i,m,used):
    if i==len(order): 
        if {frozenset(m[x] for x in t) for t in tr}==tr: autos.append(dict(m))
        return
    x=order[i]; prev=[(p,z) for p,z in pairs.items() if z==x and all(q in m for q in p)]
    cand=[pairs.get(frozenset(m[q] for q in prev[0][0]))] if prev else names
    for y in cand:
        if y is None or y in used or deg[y]!=deg[x]: continue
        m[x]=y;
        if all(pairs.get(frozenset(m[q] for q in p))==y for p,z in prev): rec(i+1,m,used|{y})
        del m[x]
rec(0,{},set()); print('renamings that keep the 48 triples:',len(autos),'; identity and reversal among them:',I in autos,rev in autos)
N=len(Q); allS=[[signs(d,m) for m in autos] for d in D]
for i in range(7):
    row=[]
    for j in range(7):
        if j<=i: continue
        best=min(min(x,N-x) for m in range(len(autos)) for x in [sum(a!=b for a,b in zip(allS[i][autos.index(I)],allS[j][m]))])
        row.append((j+1,best))
    print('6x8-%d: least number of different determinant signs (of %d) to later files:'%(i+1,N),row,flush=True)
# 4. listed corners shared by files
R={f[9:-5]:json.load(open(f))['corners'] for f in glob.glob('../grids/*')}
print('identical corners in two files:',{(a,b):sum(x in R[b] for x in R[a]) for a,b in itertools.combinations(sorted(R),2) if sum(x in R[b] for x in R[a])>3})
