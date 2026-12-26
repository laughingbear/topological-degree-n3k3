from lib import *
def P(*p): return [list(q)+[1] for q in p]
def report(name,X,T,want):
    e=sum(len(set(t)&set(u))>1 for t,u in itertools.combinations(T,2))
    def pr(t,u):
        s=pair_system(X,t,u);a=decide(*s);b=exact_simplex(*s[:2]);assert a[0]==b[0];return a[0]=='P'
    c=sum(pr(t,u) for t,u in itertools.combinations(T,2)); o=0; wit=None
    for q in itertools.combinations(T,3):
        r=[]
        for p in itertools.permutations(q):
            s=triple_system(X,p);a=decide(*s);b=exact_simplex(*s[:2]);assert a[0]==b[0];r.append(a[0])
            if a[0]=='P' and not wit: wit=(p,[str(x) for x in a[1]])
        assert len(set(r))==1       # order of the triple never matters
        o+=r[0]=='P'
    print(name,'| shared edges',e,'crossings',c,'circles',o,'| expected',want,'OK' if (e,c,o)==want else 'WRONG'); return wit
T3=[(0,1,2),(3,4,5),(6,7,8)]
# three long thin triangles, sides of a big triangle in plan; each starts low and ends high
def planks(h):
    import math
    pts=[(0,0),(100,0),(50,87)]; X=[]
    for i in range(3):
        a,b=pts[i],pts[(i+1)%3]; dx,dy=b[0]-a[0],b[1]-a[1]
        s=(10*a[0]-3*dx,10*a[1]-3*dy); e=(10*b[0]+3*dx,10*b[1]+3*dy)
        X+=P((s[0],s[1],-h),(e[0]-dy//4,e[1]+dx//4,h),(e[0]+dy//4,e[1]-dx//4,h))
    return X
w=report('circle, no crossing',planks(100),T3,(0,0,1)); print('  witness',w)
X=planks(100)
report('same, third lifted off',X[:6]+[[x,y,z+1000,1] for x,y,z,_ in X[6:]],T3,(0,0,0))
X=P((0,0,0),(10,0,0),(0,10,0),(2,2,-5),(3,3,5),(20,20,1),(50,50,50),(51,50,50),(50,51,50))
report('one crossing',X,T3,(0,1,1))
report('touching: corner inside other triangle',P((0,0,0),(10,0,0),(0,10,0),(2,2,0),(3,3,5),(20,20,1)),T3[:2],(0,1,0))
report('touching corner to edge',P((0,0,0),(10,0,0),(0,10,0),(5,0,0),(5,-3,5),(20,-20,1)),T3[:2],(0,1,0))
report('one shared corner, no crossing',P((0,0,0),(10,0,0),(0,10,0),(-3,-3,5),(-4,-3,5)),[(0,1,2),(0,3,4)],(0,0,0))
report('one shared corner, crossing',P((0,0,0),(10,0,0),(0,10,0),(5,5,3),(5,5,-4)),[(0,1,2),(0,3,4)],(0,1,0))
report('shared edge',P((0,0,0),(10,0,0),(0,10,0),(0,0,7)),[(0,1,2),(0,1,3)],(1,0,0))
report('shared edge, folded on top',P((0,0,0),(10,0,0),(0,10,0),(1,3,0)),[(0,1,2),(0,1,3)],(1,1,0))
# circle in which pairs share corners: plank ends joined
# damaged real grids: one corner moved
import sys
for f in ('6x8-1','7x7','5x9'):
    g=json.load(open('../grids/%s.json'%f)); T=[tuple(t) for t in g['triangles']]; rnd=random.Random(5); found=0
    for trial in range(400):
        X=[list(c) for c in g['corners']]; i=rnd.randrange(len(X)); j=rnd.randrange(len(X)); s=rnd.choice([1,2,3,5,8]) 
        X[i]=[10*a+s*b for a,b in zip(X[i],X[j])]
        if i==j: continue
        c=sum(decide(*pair_system(X,t,u))[0]=='P' for t,u in itertools.combinations(T,2) if i in t+u)
        if c: 
            if trial<4: print(f,'corner',i,'moved towards',j,': crossings',c)
            continue
        o=[q for q in itertools.combinations(T,3) if any(i in t for t in q)]
        rnd.shuffle(o); nc=0; ex=None
        for q in o:
            r=decide(*triple_system(X,q))
            if r[0]=='P': nc+=1; ex=ex or (q,[str(x) for x in r[1]])
        print(f,'corner',i,'moved',s,'/10 towards',j,': crossings 0, circles',nc,ex[0] if ex else '',flush=True)
        found+=1
        if nc or found>=4: break
