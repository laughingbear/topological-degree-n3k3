from my import *
BASE=lambda m:([(0,1,2,5),(0,1,2,-3),(0,1,-4,-2),(-1,0,2,4),(0,1,m,m+2),(-1,0,1,-m-1),(-1,0,1,-m)],
 [(-2,-1,0,1),(-1,0,1,2),(-4,-3,0,1),(-3,-2,1,2),(-2,-1,1,2),(-m-1,-m,0,1),(-m+1,-m+2,1,2)])
def sph(V,m):
    n,o=BASE(m); sh=lambda B:{tuple(sorted((x+r)%V for x in f)) for f in B for r in range(0,V,2)}
    C={tuple(sorted({i,(i+1)%V,j,(j+1)%V})) for i in range(V) for j in range(V)}; C={f for f in C if len(f)==4}
    N,O=sh(n),sh(o); assert O<=C and not N&C and len(N)==len(O)==7*V//2, (V,m)
    return (C-O)|N
if __name__=='__main__':
    ok=0;bad=[]
    for V in range(12,62,2):
        for m in range(3,V-3,2):
            try: F=sph(V,m)
            except AssertionError: bad.append((V,m,'overlap')); continue
            t=defaultdict(int)
            for f in F:
                for r in itertools.combinations(f,3): t[r]+=1
            closed=all(x==2 for x in t.values())
            d=degs(F); h=defaultdict(int)
            for x in d.values(): h[x]+=1
            # vertex links: 2-spheres (euler + connected; closed surface)
            links=True
            for v in (0,1):
                L=[tuple(x for x in f if x!=v) for f in F if v in f]
                E=defaultdict(list)
                for tr in L:
                    for e in itertools.combinations(tr,2):E[e].append(tr)
                vs={x for tr in L for x in tr}
                seen={L[0]};st=[L[0]]
                while st:
                    tr=st.pop()
                    for e in itertools.combinations(tr,2):
                        for u in E[e]:
                            if u not in seen: seen.add(u);st.append(u)
                # vertex-links of link are cycles: checked via edge count per vertex connectivity
                links&= all(len(x)==2 for x in E.values()) and len(seen)==len(L) and len(vs)-len(E)+len(L)==2
            exp=defaultdict(int); 
            for a,b in((3,3*V),(5,3*V),(7,V//2),(V-5,V//2),(V-4,V//2)): exp[a]+=b
            exp[4]+=V*(V-1)//2-15*V//2
            good=closed and links and len(d)==V*(V-1)//2 and dict(h)==dict(exp)
            if good: ok+=1
            else: bad.append((V,m,closed,links,len(d)==V*(V-1)//2,sum(1 for x in d.values() if x!=4)/V))
            if (m>=7 and V-m-2>=7)!=good: print('unexpected',V,m,good,bad[-1:])
    print('good',ok,'expected set m odd, 7<=m<=V-9'); print([b for b in bad if b[0]<=18])
