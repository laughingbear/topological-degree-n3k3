import sys,os;H='/home/claude/blitzC/h10-build';sys.path[:0]=[H+'/p2',H]
sys.dont_write_bytecode=True
from word import load,trace
import collections
def runs(W):
    f=collections.defaultdict(list);g=collections.defaultdict(list)
    for s,(a,b) in enumerate(zip(W,W[1:])):
        a=a[0];b=b[0]
        if a[0]!=b[0]:f[frozenset((a[0],b[0]))].append(s)
        elif a[1]!=b[1]:g[frozenset((a[1],b[1]))].append(s)
    h=collections.Counter();best=None
    for w,x in f.items():
        for v,y in g.items():
            m=sorted([(s,0) for s in x]+[(s,1) for s in y]);r=1+sum(a[1]!=b[1] for a,b in zip(m,m[1:]))
            h[r]+=1
            if best is None or r>best[0]:best=(r,sorted(w),sorted(v),m)
    return h,best
if __name__=='__main__':
    for fn in sys.argv[1:]:
        C=load(fn);W=trace(*C);h,b=runs(W);print(fn.split('/')[-1],[len(c) for c in C],'cells',len(W),dict(sorted(h.items())),b if len(W)<200 else b[:3],flush=True)
