import random,itertools as I
def collapsible(v,rg):      # each new point closes exactly one member with an unused pair: e=v-3 (3-partite not demanded)
    E=[(0,1,2),(0,3,4)];U={frozenset(p) for t in E for p in I.combinations(t,2)}
    for x in range(5,v):
        while 1:
            a,b=rg.sample(range(x),2)
            if frozenset((a,b)) not in U:break
        t=(a,b,x);E.append(t);U|={frozenset(p) for p in I.combinations(t,2)}
    return E
def cubic(e,rg):            # e members, each point in exactly 2 members (3e/2 points), = random simple cubic graph, points=edges
    while 1:
        st=[i for i in range(e) for _ in range(3)];rg.shuffle(st)
        ed=[tuple(sorted(st[i:i+2])) for i in range(0,3*e,2)]
        if len(set(ed))==len(ed) and all(a!=b for a,b in ed):break
    return [tuple(j for j,x in enumerate(ed) if i in x) for i in range(e)]
def denseparse(v,e,rg,ex=3,kmax=6,part=True):  # random 3-partite linear, all sub-patterns (local check by growth) with points>=members+ex
    import collections
    while 1:
        A=[p%3 for p in range(v)];G=[[p for p in range(v) if p%3==c] for c in range(3)];E=[];U=set();bad=0
        while len(E)<e and bad<3000:
            t=tuple(rg.choice(g) for g in G);prs=[frozenset(p) for p in I.combinations(t,2)]
            if any(p in U for p in prs):bad+=1;continue
            if not oksub(E,t,ex):bad+=1;continue
            E.append(t);U|=set(prs)
        if len(E)==e:return E
def oksub(E,t,ex):
    # max over sub-patterns S containing t of |S|-|points(S)| must be <= -ex : closure problem = max-flow; small sizes, so use matching: |S|-|N(S)| via augmenting
    # Hall type: with t forced: max_S (|S| - |N(S) \ t|) <= 3-ex, S subset of E (t itself adds 1): need 1+max_S(|S|-|N(S)\t|)-3 <= -ex
    match={}
    def aug(i,seen):
        for p in E[i]:
            if p in t or p in seen:continue
            seen.add(p)
            if p not in match or aug(match[p],seen):match[p]=i;return True
        return False
    d=sum(not aug(i,set()) for i in range(len(E)))   # deficiency = max_S(|S|-|N(S)\t|)
    if d==0 and False:pass
    if len(E)==0:return True
    # d counts S possibly empty (0). S={t} alone has 1-3=-2 allowed (single member). For |S|>=1 need 1+d'-3<=-ex
    if d>2-ex: 
        return False if d>0 or ex>2 and False else True
    return True
