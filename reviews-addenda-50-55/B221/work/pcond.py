# conditions P1', P2', P3 read off every single sign clause of B220's program, pattern by pattern (own check of the clauses, not of the comments)
import sys;sys.path.insert(0,'/home/claude/gap1/B220/work')
import sat,itertools as I
for P in sat.read('/home/claude/gap1/B220/work/final137.pat'):
    T=[set(t) for t in P.tets];seen={0};ch=1
    while ch:
        ch=0
        for i in range(len(T)):
            if i not in seen and any(len(T[i]&T[j])==3 for j in seen):seen.add(i);ch=1
    conn=len(seen)==len(T);corners=set().union(*T)==set(range(P.n))
    fc={}
    for t in P.tets:
        for f,s in(((0,1,2),'q'),((2,3,0),'q'),((3,0,1),'p'),((1,2,3),'p')):fc.setdefault(frozenset(t[x] for x in f),[]).append(s)
    own=set();objok=True;sides=[]
    for o in P.objs:
        if o[0]=='S':sides.append(o[1]);continue
        objok&=fc.get(frozenset(o[2]))==[o[1]];own|={frozenset(e) for e in I.combinations(o[2],2)}
        if o[0]=='M':sides+=[(o[2][0],o[2][1]),(o[2][0],o[2][2])]
    ringok=all((a-b)%P.n in(1,P.n-1) for a,b in sides);sown=all(frozenset(o[1]) in own for o in P.objs if o[0]=='S')
    par=P.mode=='par';M=sat.Model(P,par,True);L=M.L;inv={v:k for k,v in L.V.d.items()};b1=b2=b3=0;nc=0;lev=0
    kind=set()
    for c in M.C:
        ks=[(inv[abs(l)],l>0) for l in c];sv=[k for k,p in ks if k[0]=='s']
        if not sv or not any(k[0]=='N' for k,p in ks):continue      # relations and kinds of the pattern's own triangles
        nc+=1;(_,t,sg),pos=[(k,p) for k,p in ks if k[0]=='N'][0];assert not pos
        bey=set()
        for k,p in ks:
            if k[0]=='c':
                x=[y for y in k[1] if y not in t]
                if len(x)==1 and set(t)<=set(k[1]):
                    s=sat.psign(tuple(t)+(x[0],))*(1 if p else -1)      # literal says: x on side s
                    if s==-sg:bey.add(x[0])                             # clause bites only if x on side sg
        g=M.g;isg=any(g in k[1] for k in sv) if g is not None else False
        al=(set(t)|bey)-({g} if g is not None else set())
        if g is not None and isg and g not in bey:b3+=0 if any(k[0]=='c' and g in k[1] for k,p in ks) else 1
        if 0 not in al and 1 not in al:b1+=1
        rc=al-{0,1};lev=max(lev,len(bey-{g}))
        if len(rc)<3 and not(len(rc)==2 and frozenset(x-2 for x in rc) in own and not bey-{g}):b2+=1
    print(P.idx,len(P.tets),P.n,"P1' fails in %d"%b1,"P2' fails in %d"%b2,'of',nc,'parity' if par else 'no parity',"P3 fails in %d"%b3,'connected' if conn else 'NOT CONNECTED','corners ok' if corners else 'CORNERS','objects on border' if objok else 'OBJECT?','ring ok' if ringok else 'RING?','S own' if sown else 'S not own',flush=True)
