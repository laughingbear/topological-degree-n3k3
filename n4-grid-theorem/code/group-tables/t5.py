# random 3-coloured patterns that are sparse in the strict sense (every part of e>=2 members has >= e+3 points) and as large as possible (points - members = 3)
from t3 import *
def okadd(E,t):
    for b in range(len(E)):
        F=set(t)|set(E[b]);m={}
        if len(F)<5:return False
        def aug(i,seen):
            for p in E[i]:
                if p in F or p in seen:continue
                seen.add(p)
                if p not in m or aug(m[p],seen):m[p]=i;return True
            return False
        d=0
        for i in range(len(E)):
            if i!=b and not aug(i,set()):
                d+=1
                if len(F)-2-d<3:return False
    return True
def make(V,rg,slack=3):
    G=[[p for p in range(V) if p%3==c] for c in range(3)]
    while 1:
        E=[];bad=0
        while len(E)<V-slack and bad<3000:
            t=tuple(rg.choice(g) for g in G)
            if any(len(set(t)&set(x))>1 for x in E) or not okadd(E,t):bad+=1;continue
            E.append(t)
        if len(E)==V-slack and len({p for t in E for p in t})==V:return E
if __name__=='__main__':
    rg=random.Random(int(sys.argv[1]));sec=float(sys.argv[2])
    for V in map(int,sys.argv[3:]):
        for k in range(4):
            t0=time.time();E=make(V,rg);t1=time.time();R,m=realise(V,E,seed=k+1,sec=sec)
            deg=[sum(p in t for t in E) for p in range(V)]
            print('sparse, 3-coloured, points',V,'members',len(E),'2-core',len(core2(E)),'largest degree',max(deg),'convex, exact:',bool(R),m[:70],'(made in %.0fs)'%(t1-t0),flush=True)
