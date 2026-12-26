# B220: reads A2's pattern file (format only) and writes patterns in the own text format.
# own format, one pattern:  "pattern i", "nodes a,b,c,d ..." (corners 0..n-1 in circular order; ac side of the q-fan, bd of the p-fan),
#  "T s x y z kind" (face is a triangle of fan s; kind * 5 X or 1:c), "M s c l r", "H s x y z", "S x y", "ring x,y ..." (told ring sides)
import pickle,sys,itertools
class U(pickle.Unpickler):
    def find_class(self,m,n): raise Exception('no classes allowed')
F=[(0,1,2),(2,3,0),(3,0,1),(1,2,3)]   # 0,1 q-faces; 2,3 p-faces
DI=[(0,2),(0,2),(1,3),(1,3)]
def circ(tets):
    """circular order from the gluing: start with one node, insert each new corner"""
    ring=list(tets[0]); todo=list(tets[1:])
    while todo:
        for t in todo:
            new=[x for x in t if x not in ring]
            if len(new)==1:
                i=t.index(new[0]); l=t[i-1]; r=t[(i+1)%4]
                il=ring.index(l)
                # new corner anywhere on the arc between l and r (cyclic direction of ring)
                if ring[(il+1)%len(ring)]!=r: return None
                ring.insert(il+1,new[0]); todo.remove(t); break
        else: return None
    return ring
def options(nodes,links):
    n=len(nodes); res=[]
    lab=[nd[0][0] for nd in nodes]
    order=[];seen={0}
    st=[0]
    while st:
        i=st.pop()
        for f,(j,g) in links[i].items():
            if j not in seen: seen.add(j); order.append((i,f,j,g)); st.append(j)
    assert len(seen)==n
    def rec(k,tets,cnt):
        if k==len(order): res.append([tets[i] for i in range(n)]); return
        i,f,j,g=order[k]; T=tets[i]; tri=[T[x] for x in F[f]]
        for rot in range(3):
            tt=tri[rot:]+tri[:rot]
            N=[None]*4
            for x,c in zip(F[g],tt): N[x]=c
            N[N.index(None)]=cnt
            ok=True
            for x in range(4):      # sides of N that are corners of T: labels
                a,b=N[x],N[(x+1)%4]
                if a in T and b in T:
                    pa,pb=T.index(a),T.index(b)
                    if (pa-pb)%2==0: want='Q' if pa%2==0 else 'P'
                    else:
                        want=lab[i][pa if (pa+1)%4==pb else pb]
                    if lab[j][x]!=want: ok=False
            for x,y in ((0,2),(1,3)):
                a,b=N[x],N[y]
                if a in T and b in T:
                    pa,pb=T.index(a),T.index(b)
                    if (pa-pb)%2==0: ok=False
                    elif lab[i][pa if (pa+1)%4==pb else pb]!=('Q' if x==0 else 'P'): ok=False
            if ok: t2=dict(tets); t2[j]=tuple(N); rec(k+1,t2,cnt+1)
    rec(0,{0:(0,1,2,3)},4)
    return res
def embed(tets,ring,objs):
    """all maps object corner -> part corner that keep the circular order and put the objects on the part"""
    n=len(ring); names=sorted({c for o in objs for c in o[1][(0 if o[0] in 'WS' else 1):]})
    pos={c:i for i,c in enumerate(ring)}
    cnt={}
    for t in tets:
        for f in range(4):
            tr=frozenset(t[x] for x in F[f]); cnt.setdefault(tr,[]).append(1 if f<2 else 0)
    T4={frozenset(t) for t in tets}
    out=[]
    for sh in range(n):
        for comb in itertools.combinations(range(n),len(names)):
            for r in range(len(names)):
                seq=[ring[c] for c in comb]; seq=seq[r:]+seq[:r]; m=dict(zip(names,seq))
                ok=True
                for o in objs:
                    if o[0]=='S': continue
                    if o[0]=='W': ok=frozenset(m[c] for c in o[1]) in T4
                    else:
                        ok=cnt.get(frozenset(m[c] for c in o[1][1:]))==[o[1][0]]
                    if not ok: break
                if ok and m not in out: out.append(m)
        break
    return out
def main(inp,outp):
    pats=U(open(inp,'rb')).load(); fo=open(outp,'w'); amb=0; W=0
    for i,(nodes,links,objs,mode,st) in enumerate(pats):
        good=[]
        for tets in options(nodes,links):
            ring=circ(tets)
            if ring is None: continue
            for m in embed(tets,ring,objs):
                rn={c:j for j,c in enumerate(ring)}
                nt=[tuple(rn[c] for c in t) for t in tets]
                told=set()
                for t,nd in zip(nt,nodes):
                    for x in range(4):
                        if nd[2][x].lstrip('!')=='R': told.add(tuple(sorted((t[x],t[(x+1)%4]))))
                L=[]
                for o in objs:
                    a=[rn[m[c]] for c in o[1][(0 if o[0] in 'WS' else 1):]]
                    if o[0]=='S': L.append('S %d %d'%tuple(a))
                    elif o[0]=='T':
                        k=o[2]
                        if k.startswith('1.'): k='1:%d'%rn[m[int(k[2:])]]
                        L.append('T %s %d %d %d %s'%('pq'[o[1][0]],*a,k))
                    elif o[0]=='M': L.append('M %s %d %d %d'%('pq'[o[1][0]],*a))
                    elif o[0]=='H': L.append('H %s %d %d %d'%('pq'[o[1][0]],*a))
                    elif o[0]=='W': pass
                    else: raise Exception(o)
                # rings needed by marks / S must be told ring
                ok=True
                for l in L:
                    s=l.split()
                    if s[0]=='S' and tuple(sorted(map(int,s[1:]))) not in told: ok=False
                    if s[0]=='M':
                        c,x,y=map(int,s[2:])
                        if tuple(sorted((c,x))) not in told or tuple(sorted((c,y))) not in told: ok=False
                if ok and (nt,L) not in [(g[0],g[1]) for g in good]: good.append((nt,L,told,len(ring)))
        if len(good)!=1: amb+=1; print('pattern',i,'has',len(good),'readings',file=sys.stderr)
        if not good: raise SystemExit('cannot read pattern %d'%i)
        nt,L,told,n=good[0]
        print('pattern',i,file=fo); print('nodes',n,' '.join(','.join(map(str,t)) for t in nt),file=fo)
        for l in L: print(l,file=fo)
        print('told',' '.join('%d,%d'%t for t in sorted(told)),file=fo)
        print('mode',' '.join(mode) if mode else 'par',file=fo)
    print(len(pats),'patterns,',amb,'with not exactly one reading')
if __name__=='__main__': main(*sys.argv[1:3])
