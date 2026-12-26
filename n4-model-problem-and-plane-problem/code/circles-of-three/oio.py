import sys,itertools,collections
from ex import *
def analyse(fn,J,K):
    d,mem=load(fn,J,K,1);C=Conf(d);B,bad=order(C,mem)
    if bad: return None
    ix={m:i for i,m in enumerate(mem)}
    def bef(a,b):
        i,j=ix[a],ix[b]; return B[i,j]==1 if i<j else B[j,i]==-1
    res={}
    for a in mem:
        for b in mem:
            if not(b[1]<a[1] and b[2]<a[2] and bef(a,b)): continue
            for c in mem:
                if b[1]<c[1] and b[2]<c[2] and bef(b,c): res[a,b,c]=circle(C,a,b,c)
    return res
if __name__=='__main__':
    J,K=int(sys.argv[1]),int(sys.argv[2]);cnt=collections.Counter();yes=collections.Counter();n=0
    for fn in sys.argv[3:]:
        try:r=analyse(fn,J,K)
        except Exception as e: print(fn,e);continue
        if r is None: print(fn,'crossing');continue
        n+=1
        for k,v in r.items():
            cnt[k]+=1;yes[k]+=v
        print(fn,sum(r.values()),'of',len(r),flush=True)
    print('solutions',n)
    al=[k for k in cnt if yes[k]==cnt[k]];no=[k for k in cnt if yes[k]<cnt[k]]
    print('always circle',len(al),'not always',len(no))
    for k in sorted(no): print('  NOT',k,yes[k],'/',cnt[k])
    print('ALWAYS');[print('  ',k,cnt[k]) for k in sorted(al)]
