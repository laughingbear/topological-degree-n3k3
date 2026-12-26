# reads "tree" lines of starfix: gives Fan(p),Fan(q), signs, surface bits, tetrahedra with corners numbered in circular order
FC=[(0,1,2),(2,3,0),(3,0,1),(1,2,3)];EC=[(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
def parse(l):
    N=[]
    for x in l.split()[1:]:
        a=list(map(int,x.split(',')));N.append((a[:4],a[4],[(a[5+2*i],a[6+2*i]) for i in range(4)]))
    ring=None
    ring=list(N[0][0])
    for c,sw,_ in N[1:]:
        d=c[3];i,j=ring.index(c[2]),ring.index(c[0]);n=len(ring)
        if (i+1)%n==j: ring.insert(i+1,d)
        elif (j+1)%n==i: ring.insert(j+1,d)
        else: raise Exception('order')
    pos={c:i for i,c in enumerate(ring)}
    F=(set(),set());neg=({},{});surf=(set(),set());T4=[];feat=[0]*10
    for c,sw,fs in N:
        T4.append(frozenset(pos[x] for x in c))
        for f in range(4):
            k,m=fs[f]
            if k<0: continue
            s=(1 if f<2 else 0)^sw          # q-faces: fan 1
            t=tuple(sorted(pos[c[x]] for x in FC[f]));F[s].add(t);feat[k]+=1
            neg[s][t]={tuple(sorted((pos[c[EC[e][0]]],pos[c[EC[e][1]]]))) for e in range(6) if m>>e&1}
            if k in(0,2,5,8): surf[s].add(t)
    return len(ring),T4,F,neg,surf,feat
