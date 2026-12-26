# compare my complete list with B220's count of rooted stars (no patterns, no table), feature by feature; also count F<3/25 up to k=12
from trees import *
import sys,collections,time
N=['mark','u','a1','a2','M','Xb','h','b2','bs','bi']
def feats(k,F):
    C=collections.Counter()
    for w,o in decor(k,F):
        v=[0]*10
        for z in o: v[N.index(z[3])]+=1
        C[tuple(v)]+=1
    return C
th=collections.defaultdict(int)
for l in open('../B220/work/b_none.txt'):
    a=l.replace(':','').split(); th[tuple(map(int,a[1:12]))]=int(a[12])
print('degrees there',sorted({x[0] for x in th}))
mine=collections.defaultdict(int); t0=time.time()
for k,S in level(int(sys.argv[1])):
    tot=bad=0
    for st in S:
        A=feats(k,st[1]);B=feats(k,st[2])
        if not A or not B: continue
        aut=sum(img(st,f,s)==st for f in maps(k) for s in(0,1))
        lv=sum(sum(1 for i in range(4) if tuple(t[:i]+t[i+1:]) not in st[1]|st[2])==1 for t in st[3])
        for x,n in A.items():
            for y,m in B.items():
                v=tuple(p+q for p,q in zip(x,y)); mine[(k,)+v]+=n*m*lv*8/aut
                tot+=n*m
                if sum(c*WT[z] for c,z in zip(v,N))<2024: bad+=n*m
    print(k,len(S),'decorated',tot,'F<3/25:',bad,'%.0fs'%(time.time()-t0),flush=True)
ks={x[0] for x in th}
d=[x for x in set(th)|{y for y in mine if y[0] in ks and y[0]>4} if th.get(x,0)!=mine.get(x,0)]
print('differences',len(d),d[:3],'types',len(th))
