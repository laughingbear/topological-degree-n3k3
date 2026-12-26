import sys,random; sys.path.insert(0,'/home/claude/cr/src')
from exact import read,surface,normal,dot
from itertools import combinations
from om import model,same
random.seed(3); C,lit=model(9); C1=[c for c in C]; n9=9; viol=0; tests=0
sh=read('/home/claude/cr/BEST-shapes.txt')
def signs(X,idx):
    val={}
    for i,c in enumerate(combinations(range(len(idx)),5)):
        d=dot(normal(*[X[idx[k]] for k in c[:4]]),X[idx[c[4]]]); val[i+1]=d>0
    return val
for h,X in sh[4:14]:
    for _ in range(3):
        idx=random.sample(range(len(X)),9); v=signs(X,idx); tests+=1
        viol+=sum(not any(v[abs(l)]==(l>0) for l in c) for c in C)
print('sign rules on',tests,'random 9-corner parts of real shapes: violated clauses',viol)
# real cases of an edge of degree 5 with both ends normal: named 7 corners must satisfy the extra clauses too; ring = x,p,q + two fan neighbours?
real=0;good=0
for h,X in sh[4:24]:
    V=len(X);F=surface(X,range(V)); ring={}
    for t in F:
        for e in combinations(t,2): ring.setdefault(e,set()).update(set(t)-set(e))
    d=lambda a,b:len(ring[(min(a,b),max(a,b))])
    for x in range(V):
        E={frozenset(c) for t in F if x in t for c in combinations([i for i in t if i!=x],2)}
        D=[c for c in combinations([i for i in range(V) if i!=x],4) if all(frozenset(y) in E for y in combinations(c,2))]
        for u,v in combinations([i for i in range(V) if i!=x],2):
            if d(x,u)==4 and d(x,v)==4 and d(u,v)==5:
                T=[t for t in D if u in t and v in t]
                if len(T)!=1: continue
                p,q=set(T[0])-{u,v}; a=[t for t in D if u in t and v not in t][0]; b=[t for t in D if v in t and u not in t][0]
                v2=(set(a)-{u,p,q}).pop() if {p,q}<=set(a) else None; u2=(set(b)-{v,p,q}).pop() if {p,q}<=set(b) else None
                real+=1; good+= ring[(u,v)]=={x,p,q,v2,u2}
print('real edges of this kind',real,', ring is x,p,q and the two fan neighbours in',good)
