# own exact tests for P743: groups lemma counts, fixed groups trees (segment lemma, fact)
import random,sys,itertools as I
from collections import Counter,defaultdict
random.seed(int(sys.argv[1])); cnt=Counter()
def hyper(p):
    a=p[0];m=[[x-y for x,y in zip(q,a)] for q in p[1:]]
    def d3(c):
        (x,y,z)=[[r[j] for j in c] for r in m]
        return x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])+x[2]*(y[0]*z[1]-y[1]*z[0])
    n=[d3((1,2,3)),-d3((0,2,3)),d3((0,1,3)),-d3((0,1,2))]
    return n,sum(x*y for x,y in zip(n,a))
def hull(P):
    F=[]
    for S in I.combinations(range(len(P)),4):
        n,c=hyper([P[i] for i in S]);pos=neg=0
        for i,p in enumerate(P):
            if i in S: continue
            v=n[0]*p[0]+n[1]*p[1]+n[2]*p[2]+n[3]*p[3]-c
            if v>0:pos=1
            elif v<0:neg=1
            else: raise ValueError
            if pos and neg:break
        else: F.append(S)
    return F
rnd=lambda R=60:[random.randint(-R,R) for _ in range(4)]
def curve(R=9):
    t=random.randint(-R,R);return [30*t+random.randint(-2,2),4*t*t+random.randint(-2,2),t**3//2+random.randint(-2,2),t**4//20+random.randint(-2,2)]
def groups():
    k=random.choice([5,6,7]);
    while 1:
        q=[rnd() for _ in range(k)]
        try:FQ=hull(q)
        except ValueError:continue
        if len({x for S in FQ for x in S})==k:break
    ns=[random.randint(1,5) for _ in range(k)]
    while sum(ns)>19: ns[random.randrange(k)]=1
    A=[[ (curve() if random.random()<.6 else rnd()) for _ in range(n)] for n in ns]
    res=[]
    for M in (10**9,10**14):
        res.append(hull([[M*x+y for x,y in zip(q[i],a)] for i in range(k) for a in A[i]]))
    if res[0]!=res[1]:cnt['groups eps not small']+=1;return
    own=[i for i in range(k) for a in A[i]];F=res[0];V=len(own)
    e22=defaultdict(set);n31=Counter();n211=Counter();n1111=0;n4=Counter();c=Counter()
    triQ={t for S in FQ for t in I.combinations(S,3)}
    for S in F:
        g=Counter(own[x] for x in S);ty=tuple(sorted(g.values()));cnt['type %s'%(ty,)]+=1;c[ty]+=1
        by={i:tuple(x for x in S if own[x]==i) for i in g}
        if ty==(2,2):
            i,j=by;e22[i,j].add(by[i]);e22[j,i].add(by[j])
        elif ty==(1,3):
            i=[i for i in g if g[i]==3][0];j=[j for j in g if j!=i][0];n31[i,j]+=1
        elif ty==(1,1,2):
            i=[i for i in g if g[i]==2][0];o=tuple(sorted(set(g)-{i}));n211[i,o]+=1
            if tuple(sorted(g)) not in triQ:cnt['BAD 211 not triangle of Q']+=1
        elif ty==(4,):n4[own[S[0]]]+=1
        else:
            if tuple(sorted(g)) not in FQ:cnt['BAD 1111']+=1
    if c[(1,1,1,1)]!=len(FQ):cnt['BAD 1111 count']+=1
    for (i,j),s in e22.items():
        n=ns[i]
        if len(s)>(3*n-6 if n>2 else 1):cnt['BAD 22']+=1
        if len(s)==(3*n-6) and n>2:cnt['22 tight']+=1
    for (i,j),s in n31.items():
        if s>2*ns[i]-4:cnt['BAD 31']+=1
    for (i,o),s in n211.items():
        if s>ns[i]:cnt['BAD 211']+=1
        if s==ns[i]:cnt['211 tight']+=1
    for i,s in n4.items():
        if s>ns[i]*max(1,ns[i]-3)/2 and ns[i]>4:cnt['BAD 4']+=1
    cnt['groups shapes']+=1
def tree():
    # node: children list; leaves indexes; fixed groups; depth scales
    nodes=[dict(ch=[],par=None,vec=None)];target=random.randint(12,18)
    def leaves():return [i for i,n in enumerate(nodes) if not n['ch']]
    first=True;mode=random.random()
    while len(leaves())<target:
        L=leaves();p=max(L) if random.random()<mode else random.choice(L);k=random.choice([5,6]) if first else random.choice([2,2,3,4]);first=False
        for _ in range(k):
            nodes.append(dict(ch=[],par=p,vec=curve() if random.random()<.5 else rnd()));nodes[p]['ch'].append(len(nodes)-1)
    path={}
    for l in leaves():
        v=[];x=l
        while nodes[x]['par'] is not None:v.append(nodes[x]['vec']);x=nodes[x]['par']
        path[l]=v[::-1]
    md=max(map(len,path.values()))
    if md>6:cnt['tree too deep']+=1;return
    L=sorted(path);out=[]
    # scales: ratio shrinks superexponentially: exponent e_d
    for b in (7,10):
        ex=[b*(2**d-1) for d in range(md)];top=ex[-1]
        P=[[sum(v[c]*10**(top-ex[d]) for d,v in enumerate(path[l])) for c in range(4)] for l in L]
        try:out.append(hull(P))
        except ValueError:cnt['degenerate']+=1;return
    if out[0]!=out[1]:cnt['tree eps not small']+=1;return
    F=[tuple(L[i] for i in S) for S in out[0]];keep={x for S in F for x in S}
    # drop non corners: hull unchanged
    def lv(x):
        return ([x] if x in keep else []) if not nodes[x]['ch'] else [y for c in nodes[x]['ch'] for y in lv(c)]
    lvs={i:lv(i) for i in range(len(nodes))};V=len(keep);K=max([len([c for c in n['ch'] if lvs[c]]) for n in nodes])
    cnt['tree shapes']+=1;cnt['tree V sum']+=V
    anc={}
    for l in keep:
        a=[l]
        while nodes[a[-1]]['par'] is not None:a.append(nodes[a[-1]]['par'])
        anc[l]=a
    deg=Counter(e for S in F for e in I.combinations(S,2));D=max(deg.values())
    for N in (2,3,4,5):
        big={i for i in lvs if len(lvs[i])>=N}
        if not big:continue
        bc={i:[c for c in nodes[i]['ch'] if c in big] for i in big}
        units=[];stack=[0]
        while stack:
            x=stack.pop()
            if len(bc[x])>=2:units.append(('b',x,[x]));stack+=bc[x];continue
            seg=[x];col=len(lvs[x])-sum(len(lvs[c]) for c in bc[x])
            while col<N and len(bc[x])==1 and len(bc[bc[x][0]])<2:
                x=bc[x][0];seg.append(x);col+=len(lvs[x])-sum(len(lvs[c]) for c in bc[x])
            units.append(('s',seg[0],seg));stack+=bc[x]
        cl={};nseg=nb=0
        for u,(t,top,seg) in enumerate(units):
            if t=='s':nseg+=1
            else:nb+=1
            for x in seg:
                for c in nodes[x]['ch']:
                    if c not in big:
                        for l in lvs[c]:cl[l]=(u,) if t=='s' else (u,c)
        if set(cl)!=keep:cnt['BAD clusters']+=1
        if nseg*N>3*V or nb*N>V:cnt['BAD seg count']+=1
        if max(Counter(cl.values()).values())>(K+1)*N:cnt['BAD size']+=1
        small={}
        # frontier images before each unit (order units list = top-down)
        done=set();key=Counter();T4=defaultdict(int)
        far=[S for S in F if len({cl[x] for x in S})==4];cnt['far']+=len(far)
        def image(l,donenodes):
            # walk from root down while node done(expanded)
            for x in anc[l][::-1]:
                if x not in donenodes:return x
            return l
        exp=set();seen=set()
        for (t,top,seg) in units:
            before=set(exp)
            for x in seg:exp.add(x)
            if t=='s': # leaves in small children expand fully
                for x in seg:
                    for c in nodes[x]['ch']:
                        if c not in big:
                            st=[c]
                            while st:
                                y=st.pop();
                                if nodes[y]['ch']:exp.add(y);st+=nodes[y]['ch']
            for S in far:
                if S in seen:continue
                im=[image(l,exp) for l in S]
                if len(set(im))==4:
                    seen.add(S);im0=[image(l,before) for l in S];inn=[i for i in range(4) if im0[i]==top];out_=tuple(sorted(im0[i] for i in range(4) if im0[i]!=top))
                    if t=='s':
                        if len(inn)!=2:cnt['BAD seg split %d'%len(inn)]+=1
                        key[top,out_]+=1
                    else:cnt['far at branch']+=1
        for v in key.values():
            cnt['segkeys']+=1
            if v>2:cnt['BAD >2 per triangle']+=1
            if v==2:cnt['2 per triangle']+=1
        for S in far:
            if S not in seen:cnt['far seen only after small child expansions']+=1
        near=sum(v*(v-1)//2 for v in Counter(cl.values()).values())
        if D*near<len(F)-len(far):cnt['BAD W1']+=1
        # T_Delta exact form
        for De in range(4,D+2):
            Tn=sum(1 for t in {t for S in F for t in I.combinations(S,3)} if all(deg[e]<De for e in I.combinations(t,2)))
            if Tn>near*De+(K+3)*V/N*3*V*De:cnt['BAD T']+=1
    # W2
    o=list(keep);random.shuffle(o);r={x:i for i,x in enumerate(o)};tri={t for S in F for t in I.combinations(S,3)}
    for N in range(2,V):
        s=sum(1 for t in tri for b in t if abs(__import__('functools').reduce(lambda a,c:a-c,[r[x] for x in t if x!=b]))<N)
        if s>D*(N-1)*V:cnt['BAD W2']+=1
n=int(sys.argv[2])
for _ in range(n):groups();tree()
for k in sorted(cnt):print(k,cnt[k])
