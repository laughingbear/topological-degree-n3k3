# second check of the record files, written separately: hull built by adding one corner at a time, whole numbers only
import sys
def cross(P,q):
    import itertools as I
    a,b,c,d=(P[i] for i in q);M=[[x-y for x,y in zip(r,a)] for r in (b,c,d)];h=[]
    for k in range(4):
        r=[j for j in range(4) if j!=k];t=0
        for p in I.permutations(range(3)):
            s=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3));t+=s*M[0][r[p[0]]]*M[1][r[p[1]]]*M[2][r[p[2]]]
        h.append((-1)**k*t)
    return h,sum(x*y for x,y in zip(h,a))
def hull(P):
    c=[sum(P[i][k] for i in range(5)) for k in range(4)]
    def mk(q):
        h,b=cross(P,q);s=sum(x*y for x,y in zip(h,c))-5*b;assert s
        return (tuple(q),h,b) if s<0 else (tuple(q),[-x for x in h],-b)
    F=[mk([j for j in range(5) if j!=g]) for g in range(5)]
    for i in range(5,len(P)):
        vis=[];rest=[]
        for f in F:
            v=sum(x*y for x,y in zip(f[1],P[i]))-f[2];assert v;(vis if v>0 else rest).append(f)
        assert vis;T={}
        for f in vis:
            for g in range(4):
                t=f[0][:g]+f[0][g+1:];T[t]=T.get(t,0)+1
        F=rest+[mk(list(t)+[i]) for t,k in T.items() if k==1]
    return [f[0] for f in F]
for fn in sys.argv[1:]:
    P=[[int(x) for x in l.split()[:4]] for l in open(fn) if l[0]!='#'];F=hull(P);d={}
    for f in F:
        for i in range(4):
            for j in range(i): e=frozenset((f[i],f[j]));d[e]=d.get(e,0)+1
    V=len(P);assert {x for f in F for x in f}==set(range(V)) and len(d)-len(F)==V
    print(fn,'V',V,'E',len(d),'missing',V*(V-1)//2-len(d),'F',len(F),'in exactly 3:',sum(x==3 for x in d.values()),'odd:',sum(x%2 for x in d.values()))
