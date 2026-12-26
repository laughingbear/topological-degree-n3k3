# signs of glued triangles along the tree, with the node table (own code)
TAB={}
for l in open('/home/claude/gap1/B222/w220/table2.txt'): a=l.split(); TAB[int(a[0])]=[tuple(map(int,x)) for x in a[3:]]
fs=frozenset
def key(e,ac,bd,f4):
    k=0
    for x in e: k=k*3+x
    k=(k*2+ac)*2+bd
    for x in f4: k=k*3+x
    return k
def signs_ok(S,relabel=None):
    third={}
    for f,N in S.neg.items():
        for s in N: third[s]=next(iter(f-s))
    n=len(S.circ); ix=S.ix
    arc=lambda x,y,z:0<(ix[z]-ix[x])%n<(ix[y]-ix[x])%n
    nodes=[]
    for t in S.W:
        a,b,c,d=t if (ix[t[1]]-ix[t[0]])%n<(ix[t[2]]-ix[t[0]])%n else (t[0],t[3],t[2],t[1])     # turn into circular direction
        def inside(x,y):
            if fs((x,y)) in S.ring: return 0
            return 2 if arc(x,y,third[fs((x,y))]) else 1
        e=(inside(a,b),inside(b,c),inside(c,d),inside(d,a)); ac=0 if arc(a,c,third[fs((a,c))]) else 1; bd=1 if arc(b,d,third[fs((b,d))]) else 0
        F=[fs((a,b,c)),fs((c,d,a)),fs((d,a,b)),fs((b,c,d))]
        nodes.append((F,TAB[key(e,ac,bd,[0 if f not in S.B else 2 if f in S.surf else 1 for f in F])]))
    def go(i,frm):      # set of allowed signs on the triangle frm
        F,L=nodes[i]; gl=[f for f in F if f not in S.B]; ch={}
        for f in gl:
            if f!=frm: j=[x for x in S.at[f] if x!=i][0]; ch[f]=go(j,f)
        out=set()
        for w in L:
            m={f:w[2*j:2*j+2] for j,f in enumerate(gl)}
            if all(m[f] in ch[f] for f in ch): out.add(m.get(frm))
        return out
    return bool(go(0,None))
