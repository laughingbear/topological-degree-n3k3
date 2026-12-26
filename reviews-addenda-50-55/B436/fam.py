from my import *
def ham(d,V,thr):
    A=defaultdict(list)
    for (a,b),x in d.items():
        if x>=thr: A[a].append(b);A[b].append(a)
    if any(len(A[i])!=2 for i in range(V)): return None
    c=[0,A[0][0]]
    while len(c)<V:
        n=[x for x in A[c[-1]] if x!=c[-2]][0]
        if n==c[0]: break
        c.append(n)
    return c
def canon(F,V,c):
    pos={v:i for i,v in enumerate(c)}
    best=None
    for r in range(V):
        for s in (1,-1):
            G=sorted(tuple(sorted((s*pos[i]+r)%V for i in f)) for f in F)
            if best is None or G<best[0]: best=(G,r,s)
    return best[0]
def aut(F,V,c):
    pos={v:i for i,v in enumerate(c)}
    G={frozenset(pos[i] for i in f) for f in F}
    return [(s,r) for r in range(V) for s in (1,-1) if {frozenset((s*i+r)%V for i in f) for f in G}==G]
if __name__=='__main__':
    S=load('FAMILY-two-orbits.txt')+[x for x in load('BEST-shapes.txt') if any(f'V {v} 'in x[0] for v in(16,18,40,48,60))]
    for hd,P in sorted(S,key=lambda x:len(x[1])):
        V=len(P);F=hull(P,range(V));d=degs(F)
        sh=all(tuple(sorted(((i//(V//2))*(V//2)+(i+1)%(V//2)) for i in f)) in F for f in F)
        c=ham(d,V,V-5 if V<60 else 58); print('V',V,hd[8:40],'index shift is symmetry',sh, 'cycle len',c and len(c))
        if not c or len(c)<V: continue
        a=aut(F,V,c); print('  aut order',len(a),a[:4],'...')
        G=canon(F,V,c); dd=degs(G)
        by=defaultdict(lambda:defaultdict(list))
        for (i,j),x in dd.items():
            if x!=4: by[x][(j-i)%V if (j-i)<=V//2 else (j-i)-V].append(i%2 if j-i<=V//2 else j%2)
        for x in sorted(by): print('  deg',x,{abs(k):(len(v),sorted(set(v))) for k,v in sorted(by[x].items())})
        def gale(f): 
            f=set(f); 
            return sum(1 for i in range(V) if False)
        cyc={tuple(sorted((i,(i+1)%V,j,(j+1)%V))) for i in range(V) for j in range(V) if len({i,(i+1)%V,j,(j+1)%V})==4}
        print('  facets not of cyclic polytope',len(set(G)-cyc),'of',len(G), ' missing', len(cyc-set(G)))
        N=sorted(set(G)-cyc)[:0]
        orb=defaultdict(int)
        for f in set(G)-cyc:
            orb[min(tuple(sorted((x+r)%V for x in f)) for r in range(0,V,2))]+=1
        print('   ',sorted(orb))
