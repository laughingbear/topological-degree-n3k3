import itertools,collections
def facets(C):
    m=len(C);F=set()
    for i in range(m):
        for j in range(m):
            s=frozenset((C[i],C[(i+1)%m],C[j],C[(j+1)%m]))
            if len(s)==4:F.add(s)
    return F
for V in range(7,16):
    K=facets(list(range(V))); deg=collections.Counter(frozenset(e) for t in K for e in itertools.combinations(t,2))
    assert len(deg)==V*(V-1)//2
    E3=[e for e in deg if deg[e]==3]; inn=collections.Counter()
    for v in range(V):
        N=[t for t in facets([x for x in range(V) if x!=v]) if t not in K]; assert len(N)==V-4
        c=collections.Counter(frozenset(f) for t in N for f in itertools.combinations(t,3))
        I=[f for f in c if c[f]==2]; assert len(I)==V-5
        for f in I: inn[f]+=1; assert not any(f<=t for t in K)
        # tree data
        td=collections.Counter(sum(frozenset(f) in I for f in itertools.combinations(t,3)) for t in N)
        lv=sum(v in e for e in E3); assert td[1]==lv==2+td[3]+2*td[4]
    links=[]
    for e in E3:
        links.append(frozenset().union(*[t for t in K if e<=t])-e)
    assert max(inn.values())<=2 and {f for f in inn if inn[f]==2}==set(links) and len(set(links))==len(E3)
    assert V*(V-5)==2*len(E3)+sum(1 for f in inn if inn[f]==1)
print('Prop 5.3 and t_1=l_v hold for cyclic shapes, V=7..15')
