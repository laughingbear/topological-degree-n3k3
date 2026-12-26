# own matcher, own adversarial trees, comparison with starfix (B220) and with the real files of A2 (table.txt rows through the binary fixp)
import random,subprocess,sys,os,itertools
from pats import *
sd=lambda t:[fs(x) for x in comb(t,2)]
class Star:
    """W: list of (a,b,c,d) with ac side of the q-fan, bd of the p-fan, corners any labels; circ: circular order; neg: triangle->set of negative sides; surf: set of triangles"""
    def __init__(s,W,circ): 
        s.W=W; s.circ=circ; s.B,s.G=border(W); s.ix={c:i for i,c in enumerate(circ)}; s.at={}
        for i,t in enumerate(W):
            for x in comb(t,3): s.at.setdefault(fs(x),[]).append(i)
        k=len(circ); s.ring={fs((circ[i],circ[(i+1)%k])) for i in range(k)}; s.neg={};s.surf=set()
def occurs(p,S):
    Q=p['W']; B={}
    adj=[]; done=[0]; order=[]
    while len(done)<len(Q):
        for j in range(len(Q)):
            if j in done: continue
            i=next((i for i in done if len(set(Q[i])&set(Q[j]))==3),None)
            if i is not None: order.append((i,j)); done.append(j); break
    for i0,t in enumerate(S.W):
        a,b,c,d=t
        for sw in (0,1):
            for u in ((a,b,c,d),(c,b,a,d),(a,d,c,b),(c,d,a,b)) if not sw else ((b,a,d,c),(d,a,b,c),(b,c,d,a),(d,c,b,a)):
                m=dict(zip(Q[0],u)); use={0:i0}; ok=True      # pattern's q-side goes to the q-side (or, exchanged, to the p-side)
                for i,j in order:
                    sh=set(Q[i])&set(Q[j]); f=fs(m[x] for x in sh); o=[x for x in S.at[f] if x!=use[i]]
                    if not o: ok=False;break
                    j2=o[0]; new=(set(Q[j])-sh).pop(); m[new]=(set(S.W[j2])-f).pop(); use[j]=j2
                    if {fs((m[Q[j][0]],m[Q[j][2]])),fs((m[Q[j][1]],m[Q[j][3]]))}!={fs((S.W[j2][0],S.W[j2][2])),fs((S.W[j2][1],S.W[j2][3]))}: ok=False;break
                    if fs((m[Q[j][0]],m[Q[j][2]]))!=(fs((S.W[j2][0],S.W[j2][2])) if not sw else fs((S.W[j2][1],S.W[j2][3]))): ok=False;break
                if not ok: continue
                if objs(p,S,m,sw): return True
    return False
def objs(p,S,m,sw):
    E={'p':0^sw,'q':1^sw}
    for s in p['S']:
        if fs(m[x] for x in s) not in S.ring: return False
    for e,t in p['M']+p['H']:
        f=fs(m[x] for x in t)
        if S.B.get(f)!=E[e] or f not in S.surf: return False
    for e,t in p['M']:
        if any(fs((m[t[0]],m[x])) not in S.ring for x in t[1:]): return False
    for e,t,k in p['T']:
        f=fs(m[x] for x in t)
        if S.B.get(f)!=E[e]: return False
        if k=='*': continue
        N=S.neg[f]
        if k=='5' and N or k=='X' and len(N)!=3: return False
        if k[0]=='1' and N!={x for x in sd(f) if m[int(k[2:])] in x}: return False
    return True
def decos(S,rnd,want=None):
    """a random clean decoration; want: function neg,surf -> score, best of many"""
    out=[]
    for e in (0,1):
        F=[f for f,x in S.B.items() if x==e]; at={}
        for f in F:
            for s in sd(f):
                if s not in S.ring: at.setdefault(s,[]).append(f)
        assert all(len(v)==2 for v in at.values())
        # all orientations through the tree of the fan (backtracking, random order)
        L=list(at); res=[]
        def rec(i,neg,left):
            if len(res)>=400: return
            if i==len(L): res.append({f:set(x) for f,x in neg.items()}); return
            for f in rnd.sample(at[L[i]],2):
                neg[f].add(L[i]); 
                for g in at[L[i]]: left[g]-=1
                if not any(left[g]==0 and len(neg[g])==1 for g in at[L[i]]): rec(i+1,neg,left)
                neg[f].discard(L[i])
                for g in at[L[i]]: left[g]+=1
        rec(0,{f:set() for f in F},{f:sum(s in at for s in sd(f)) for f in F})
        if not res: return None
        out.append(res)
    return out
def valid(W,circ):
    k=len(circ); ring={fs((circ[i],circ[(i+1)%k])) for i in range(k)}; ix={c:i for i,c in enumerate(circ)}; D=[]
    for t in W:
        i=[ix[x] for x in t]; s=sorted(i); j=s.index(i[0]); r=s[j:]+s[:j]
        if i!=r and i!=[r[0]]+r[:0:-1]: return False
        D+=[fs((t[0],t[2])),fs((t[1],t[3]))]
    if len(set(D))<len(D) or set(D)&ring: return False
    try: B,G=border(W)
    except Exception: return False
    return len(W)==k-3 and all(sorted(e)==[0,1] for e in G.values()) and len(G)==len(W)-1
def glue(W1,c1,f1,W2,c2,f2,perm):
    """glue ball 2 with its border triangle f2 on f1 of ball 1: f2[i] -> perm[i]; arcs go to arcs"""
    m=dict(zip(f2,perm)); 
    for x in c2:
        if x not in m: m[x]=('n',len(m),random.random())
    C2=[m[x] for x in c2]; pos=[C2.index(x) for x in f1_cyc(c1,perm)]
    n=len(C2)
    if not cyc3(pos): C2=C2[::-1]
    out=[]
    tri=f1_cyc(c1,perm); st=c1.index(tri[0]); c1=c1[st:]+c1[:st]; st=C2.index(tri[0]); C2=C2[st:]+C2[:st]
    a1=arcs(c1,tri);a2=arcs(C2,tri)
    for x,u,v in zip(tri,a1,a2):
        if u and v: return None
        out+=[x]+u+v
    return W1+[tuple(m[x] for x in t) for t in W2],out
def f1_cyc(c,t): return sorted(t,key=c.index)
def cyc3(p): return (p[0]<p[1])+(p[1]<p[2])+(p[2]<p[0])==2
def arcs(c,tri):
    out=[];cur=None
    for x in c:
        if x in tri: cur=[];out.append(cur)
        else: cur.append(x)
    return out
def rename(W,circ): 
    ix={c:i for i,c in enumerate(circ)}; return [tuple(ix[x] for x in t) for t in W],list(range(len(circ)))
def cut(W,circ,f):
    """two sides of the glued triangle f"""
    S=Star(W,circ); a,b=S.at[f]; 
    def comp(s,ban):
        seen={s};st=[s]
        while st:
            u=st.pop()
            for x in comb(W[u],3):
                for v in S.at[fs(x)]:
                    if v not in seen and not {u,v}=={a,b}: seen.add(v); st.append(v)
        return seen
    A=comp(a,b);B=comp(b,a)
    r=[]
    for X in (A,B): w=[W[i] for i in sorted(X)]; cs=set().union(*map(set,w)); r+=[(w,[c for c in circ if c in cs])]
    return r
def growat(W,circ,rnd,forb=()):
    """one more corner at a random ring side"""
    for _ in range(50):
        k=len(circ); i=rnd.randrange(k); b,d=circ[i],circ[(i+1)%k]
        if fs((b,d)) in forb: continue
        S=Star(W,circ); e=rnd.randrange(2)
        t=[f for f,x in S.B.items() if x==1-e and {b,d}<=f][0]; c=next(iter(t-{b,d})); a=('g',rnd.random())
        # new tetrahedron: bd is the middle side of the glued triangle's other fan ... ear b a d in fan e, sides abc, acd in fan 1-e
        W2=W+[(a,b,c,d) if 1-e==1 else (b,a,d,c)]
        circ2=circ[:i+1]+[a]+circ[i+1:]
        if valid(W2,circ2): return W2,circ2
    return W,circ
def txt(S):
    k=len(S.circ); ix=S.ix; l=[k,len(S.W)]
    for t in S.W: l+=sorted(ix[x] for x in t)
    l.append(len(S.B))
    for f,e in S.B.items():
        l+=[e]+sorted(ix[x] for x in f)+[int(f in S.surf),len(S.neg[f])]
        for s in S.neg[f]: l+=sorted(ix[x] for x in s)
    return ' '.join(map(str,l))
def setdeco(S,a,b,rnd,prob,must=()):
    S.neg={**a,**b}; S.surf={f for f in S.B if len(S.neg[f])!=2 and (f in must or rnd.random()<prob)}
