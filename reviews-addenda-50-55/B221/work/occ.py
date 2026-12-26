# B221: does a program find a pattern exactly where it really sits? own generator + own matcher against (1) B220 starfix eval (NOTABLE=1, one pattern at a time) (2) A2 v5 contains.
import sys,random,time,subprocess,os,itertools as I
from collections import Counter,defaultdict
sys.path.insert(0,'/home/claude/gap1/B221/work')
import geo
PF='/home/claude/gap1/B220/work/final137.pat';PS=geo.read(PF)
FACE=((0,1,2),(2,3,0),(3,0,1),(1,2,3))      # of (a,b,c,d): two q-faces, two p-faces
class Star:
    """grown by putting new corners into gaps of the circle; ring = circular list of corner names"""
    def __init__(s,fr):       # fr=(a,b,c,d) circular, ac side of the q fan
        s.ring=list(fr);s.T=[tuple(fr)];s.F={}
        for i,f in enumerate(FACE):s.F[frozenset(fr[x] for x in f)]='q' if i<2 else 'p'
    def adj(s,x,y):
        i,j=s.ring.index(x),s.ring.index(y);return (i-j)%len(s.ring) in(1,len(s.ring)-1)
    def add(s,t,x,y,d):       # new corner d in the gap x,y (circular neighbours) glued on the border triangle t
        z=next(iter(t-{x,y}));X=s.F.pop(t);Y='p' if X=='q' else 'q'
        i,j=s.ring.index(x),s.ring.index(y);n=len(s.ring);pos=i+1 if (j-i)%n==1 and not(n==2) else j+1
        s.ring.insert(pos,d);s.F[frozenset((x,d,y))]=Y;s.F[frozenset((x,d,z))]=X;s.F[frozenset((d,y,z))]=X;s.T.append(frozenset((x,d,y,z)))
def order(P):
    T=P['T'];o=[(0,None,None)];seen={0}
    while len(o)<len(T):
        for j in range(len(T)):
            if j in seen:continue
            for i in seen:
                f=set(T[i])&set(T[j])
                if len(f)==3:o.append((j,i,frozenset(f)));seen.add(j);break
            else:continue
            break
    return o
def host(P,rng,twist):
    """copy of the part; with twist: some gluings use another side of the shared triangle or the mirror image. returns star, wanted faces {face:(surf,kind)}, wanted ring sides, really twisted"""
    T=P['T'];o=order(P);m={0:{c:c for c in T[0]}};S=Star(T[0]);nxt=100;tw=False
    for j,i,f in o[1:]:
        g=frozenset(m[i][c] for c in f)
        d=next(c for c in T[j] if c not in f);k=T[j].index(d);x,y,z=T[j][k-1],T[j][(k+1)%4],T[j][(k+2)%4]
        if g not in S.F:return None
        ch=[(a,b) for a in g for b in g if a!=b and S.adj(a,b)]
        true=(m[i][x],m[i][y])
        if twist and rng.random()<.6 and len(ch)>1:c=rng.choice([c for c in ch if c!=true])
        elif true in ch:c=true
        elif ch:c=rng.choice(ch)
        else:return None
        tw|=c!=true;nxt+=1;S.add(g,c[0],c[1],nxt);m[j]={x:c[0],y:c[1],d:nxt,z:next(iter(g-set(c)))}
    want={};ring=[]
    for ty,f,c,kd in P['obj']:
        nd=[j for j in range(len(T)) if set(c)<=set(T[j])]
        if ty=='S':j=rng.choice(nd);ring.append((m[j][c[0]],m[j][c[1]]));continue
        j=nd[0];g=frozenset(m[j][x] for x in c)
        if g not in S.F:continue
        w=want.setdefault(g,[False,None])
        if ty in 'MH':w[0]=True
        if ty=='M':w[1]='5';ring+=[(m[j][c[0]],m[j][x]) for x in c[1:]]
        elif kd and kd!='*':w[1]=kd if kd in '5X' else m[j][int(kd[2:])]
    return S,want,ring,tw
def kinds(S,want,rng):
    side=defaultdict(list)
    for t in S.F:
        for e in I.combinations(t,2):
            if not S.adj(*e):side[S.F[t],frozenset(e)].append(t)
    assert all(len(v)==2 for v in side.values())
    es=list(side);es.sort(key=lambda e:0 if any(t in want for t in side[e]) else 1);inn=Counter(t for v in side.values() for t in v);neg={t:set() for t in S.F};left=dict(inn)
    # order along the fan: next to assigned ones
    od=[];st=[rng.choice(es)] if es else [];seen=set(st)
    pool=es[:]
    while pool:
        e=pool.pop(rng.randrange(len(pool))) if not od else next((x for x in pool if any(t in tt for t in side[x])),pool[0])
        if e in pool:pool.remove(e)
        od.append(e);tt={t for x in od for t in side[x]}
    lim=[4000]
    def fine(t):
        n=len(neg[t]);w=want.get(t)
        if w:
            if w[0] and n+left[t]>=2 and left[t]==0 and n==2:return False
            if w[1]=='5' and n:return False
            if w[1]=='X' and n+left[t]<3:return False
            if w[1] not in(None,'5','X'):
                if any(w[1] not in e for e in neg[t]) or n+left[t]<2:return False
                if left[t]==0 and n!=2:return False
        return left[t] or n!=1
    def rec(i):
        lim[0]-=1
        if lim[0]<0:return False
        if i==len(od):return True
        e=od[i];a=side[e][:];rng.shuffle(a)
        for t in a:left[t]-=1
        for t in a:
            neg[t].add(e[1])
            if fine(a[0]) and fine(a[1]) and rec(i+1):return True
            neg[t].discard(e[1])
        for t in a:left[t]+=1
        return False
    return neg if rec(0) else None
class R:pass
def final(S,neg,surf,rng):
    """names -> positions on the circle, turned / mirrored / ends exchanged at random"""
    k=len(S.ring);tu=rng.randrange(k);mi=rng.random()<.5;sw=rng.random()<.5
    pos={c:((-i if mi else i)+tu)%k for i,c in enumerate(S.ring)};g=lambda t:tuple(sorted(pos[c] for c in t));r=R();r.k=k;r.W=sorted(g(t) for t in S.T)
    r.F={'p':set(),'q':set()};r.surf={'p':set(),'q':set()};r.neg={}
    for t,f in S.F.items():
        if sw:f='q' if f=='p' else 'p'
        r.F[f].add(g(t));r.neg[f,g(t)]={g(e) for e in neg[t]}
        if t in surf:r.surf[f].add(g(t))
    return r
def sits(P,r):
    """own matcher: positions by geo.match, kinds here"""
    for m,sw in geo.match(P,r):
        ok=True
        for ty,f,c,kd in P['obj']:
            if ty!='T' or kd=='*':continue
            g=f if not sw else('q' if f=='p' else 'p');t=tuple(sorted(m[x] for x in c));N=r.neg[g,t]
            if kd=='5':ok=not N
            elif kd=='X':ok=len(N)==3
            else:z=m[int(kd[2:])];ok=N=={tuple(sorted((z,y))) for y in t if y!=z}
            if not ok:break
        if ok:return True
    return False
def loose(P,r):
    """a WRONG matcher on purpose (the error of the 109 version): tetrahedra matched one by one, only 'which face' compared at a gluing, not how the triangle is turned"""
    k=r.k;W=[frozenset(t) for t in r.W];fan={t:f for f in 'pq' for t in r.F[f]};ad=lambda x,y:(x-y)%k in(1,k-1);T=P['T']
    nb=defaultdict(list)
    for t in W:
        for x in t:nb[t-{x}].append(t)
    qs={frozenset(e) for t in r.F['q'] for e in I.combinations(t,2) if not ad(*e)}
    fr=[]
    for w in W:
        a,b,c,d=sorted(w);q=(a,b,c,d) if frozenset((a,c)) in qs else (b,c,d,a);fr.append(q)
    ix={w:i for i,w in enumerate(W)}
    def local(j,q,sw):
        m=dict(zip(T[j],q))
        for ty,f,c,kd in P['obj']:
            if not set(c)<=set(T[j]):continue
            if ty=='S':
                if not ad(m[c[0]],m[c[1]]):return False
                continue
            t=tuple(sorted(m[x] for x in c));g=f if not sw else('q' if f=='p' else 'p')
            if fan.get(t)!=g or(ty in 'MH' and t not in r.surf[g]):return False
            if ty=='M' and not(ad(m[c[0]],m[c[1]]) and ad(m[c[0]],m[c[2]])):return False
            if ty=='T' and kd!='*':
                N=r.neg[g,t]
                if (kd=='5' and N) or (kd=='X' and len(N)<3) or (kd[0]=='1' and N!={tuple(sorted((m[int(kd[2:])],m[y]))) for y in c if y!=int(kd[2:])}):return False
        return True
    def frames(i,sw):
        a,b,c,d=fr[i]
        if sw:a,b,c,d=b,c,d,a
        return [(a,b,c,d),(c,b,a,d),(a,d,c,b),(c,d,a,b)]
    o=order(P)
    def rec(n,at,used):
        if n==len(o):return True
        j,i,f=o[n]
        for sw in((0,1) if n==0 else (at['sw'],)):
            if n==0:cand=range(len(W))
            else:
                g=frozenset(at[i][T[i].index(x)] for x in f);cand=[ix[w] for w in nb[g] if ix[w] not in used]
            for w in cand:
                for q in frames(w,sw):
                    if n and frozenset(q[T[j].index(x)] for x in f)!=g:continue
                    if local(j,q,sw) and rec(n+1,{**at,j:q,'sw':sw},used|{w}):return True
        return False
    return rec(0,{},frozenset())
def make(P,rng,mode,kmax=15):
    for _ in range(50):
        h=host(P,rng,mode=='twist')
        if h is None:continue
        S,want,ring,tw=h
        if mode=='twist' and not tw:continue
        block={frozenset(e) for e in ring};nx=1000
        for _ in range(rng.choice((0,0,1,2,3,5))):
            if len(S.ring)>=kmax:break
            c=[(t,e) for t in S.F if t not in want or rng.random()<.03 for e in I.combinations(t,2) if S.adj(*e) and (frozenset(e) not in block or rng.random()<.03)]
            if not c:break
            t,e=rng.choice(c);nx+=1;want.pop(t,None);S.add(t,e[0],e[1],nx)
        w2=dict(want)
        if mode=='spoil' and w2:w2.pop(rng.choice(sorted(w2,key=sorted)))
        neg=kinds(S,w2,rng)
        if neg is None:
            w2={t:([w[0],None]) for t,w in w2.items() if rng.random()<.8};neg=kinds(S,w2,rng)
            if neg is None:continue
        surf={t for t in S.F if len(neg[t])!=2 and((t in w2 and w2[t][0]) or rng.random()<.5)}
        if len(S.ring)<5:continue
        return final(S,neg,surf,rng)
    return None
def line(r):
    l=[r.k,len(r.W)]+[x for t in r.W for x in t]+[len(r.F['p'])+len(r.F['q'])]
    for f,s in(('p',0),('q',1)):
        for t in sorted(r.F[f]):
            N=sorted(r.neg[f,t]);l+=[s,*t,int(t in r.surf[f]),len(N)]+[x for e in N for x in e]
    return ' '.join(map(str,l))
def text(P):
    o=['pattern %d'%P['id'],'nodes %d '%P['n']+' '.join(','.join(map(str,t)) for t in P['T'])]
    for ty,f,c,kd in P['obj']:o.append(' '.join([ty]+([f] if f else [])+list(map(str,c))+([kd] if kd else [])))
    return '\n'.join(o)+'\n'
def b220(P,rs):
    fn='/tmp/b221_one.pat';open(fn,'w').write(text(P))
    o=subprocess.run(['./starfix','eval',fn],cwd='/home/claude/gap1/B220/work',input='\n'.join(map(line,rs))+'\n',capture_output=True,text=True,env={'NOTABLE':'1'}).stdout.split()
    assert len(o)==len(rs),(P['id'],len(o));return [x=='0' for x in o],o
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]));N=int(sys.argv[2]);sel=eval(sys.argv[3]);A2=len(sys.argv)>4;out=[]
    if A2:
        sys.argv=['x'];os.chdir('/home/claude/gap1/A2/v5');sys.path.insert(0,'/home/claude/gap1/A2/v5/x220');sys.path.insert(0,'/home/claude/gap1/A2/v5');import run as A
        ids=[x[4] for x in A.L]
    for i in sel:
        P=PS[i];rs=[];md=[]
        for n in range(N):
            mode=('true','twist','spoil')[n%3];r=make(P,rng,mode)
            if r is None:mode='true';r=make(P,rng,mode)
            if r:rs.append(r);md.append(mode)
        ex=0;t0=time.time()
        for n in range(1500):       # extra: twisted parts that fool the wrong matcher
            if ex>=60 or time.time()-t0>4:break
            r=make(P,rng,'twist')
            if r and not sits(P,r) and loose(P,r):rs.append(r);ex+=1
        me=[sits(P,r) for r in rs];lo=[loose(P,r) for r in rs];b,raw=b220(P,rs)
        d1=sum(x!=y for x,y in zip(me,b));d2='-';over=under=und2=0
        if A2:
            j=ids.index(P['id']);d2=0
            for r,x in zip(rs,me):
                Nn,Ad=A.build(r.k,r.W,[r.F['p'],r.F['q']],[{t:r.neg[f,t] for t in r.F[f]} for f in 'pq'],[r.surf['p'],r.surf['q']]);c=bool(A.contains(A.SS[j],Nn,Ad));over+=c and not x;under+=x and not c
                if c and not x:print('  A2 only',P['id'],line(r),flush=True)
                okt=all(nd in A.KT for nd in Nn);und2+=x and not c and okt
        assert all(l or not m for l,m in zip(lo,me))
        print(P['id'],'stars',len(rs),'sits',sum(me),'sits not',len(me)-sum(me),'wrong matcher fooled',sum(l and not m for l,m in zip(lo,me)),'B220 differs',d1,'B220 only',sum(y and not x for x,y in zip(me,b)),'A2 only',over,'A2 misses',under,'of these with every tetrahedron of an allowed type',und2,flush=True)
