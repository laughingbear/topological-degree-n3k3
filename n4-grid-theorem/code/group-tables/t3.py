from lib import *;import sys,time
def rand3p(v,e,rg):
    G=[[p for p in range(v) if p%3==c] for c in range(3)]
    while 1:
        E=[];U=set();bad=0
        while len(E)<e and bad<5000:
            t=tuple(rg.choice(g) for g in G);pr=[frozenset(p) for p in I.combinations(t,2)]
            if any(p in U for p in pr):bad+=1;continue
            E.append(t);U|=set(pr)
        if len(E)==e and len({p for t in E for p in t})==v:return E
def excess(E):   # min over sub-patterns (>=1 member) of points-members, by forcing each member (matching deficiency)
    best=99
    for t in E:
        m={}
        def aug(i,seen):
            for p in E[i]:
                if p in t or p in seen:continue
                seen.add(p)
                if p not in m or aug(m[p],seen):m[p]=i;return True
            return False
        d=sum(not aug(i,set()) for i in range(len(E)) if E[i]!=t);best=min(best,3-1-d)
    return best
def excess2(E):   # least points-members over parts with >=2 members
    best=99
    for a in range(len(E)):
        for b in range(a):
            F=set(E[a])|set(E[b]);m={}
            def aug(i,seen):
                for p in E[i]:
                    if p in F or p in seen:continue
                    seen.add(p)
                    if p not in m or aug(m[p],seen):m[p]=i;return True
                return False
            d=sum(not aug(i,set()) for i in range(len(E)) if i not in(a,b));best=min(best,len(F)-2-d)
    return best
if __name__=='__main__':
    rg=random.Random(int(sys.argv[1]));V=int(sys.argv[2])
    for r in (0.8,1.0,1.2,1.4,1.6,1.8,2.0):
        e=round(r*V);ok=0;ex=[];L=[];n=5
        for k in range(n):
            E=rand3p(V,e,rg);ex.append(excess(E));R,m=realise(V,E,seed=k+1,sec=25);ok+=bool(R);L.append(m.split('best')[-1].strip()[:7] if not R else 'ok')
        print('random 3-partite v',V,'e',e,'e/v',r,'least v-e of a part',min(ex),max(ex),'convex (exact)',ok,'of',n,L,flush=True)
        if ok==0:break
