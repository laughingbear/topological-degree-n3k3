import pickle,glob,itertools,sys
def bad3(P,Q,R):
    p,r=P;a,b=Q;c,d=R
    if not(p>a and p>c and r>b and r>d): return False
    if not(a-b<p-r<=c-d): return False
    c1=r+a>=c+b;c2=p+d>c+b
    return (c1 or c2) if (a<c and b>d) else (c1 and c2)
def bad(t): return any(bad3(*u) for u in itertools.permutations(t))
if __name__=='__main__':
    for f in sorted(glob.glob('tri_*.pkl')):
        m,M,c,Z,bd,cache=pickle.load(open(f,'rb'))
        e=sum(bad(p)!=r for (S,p),r in cache.items())
        n=len(Z);cnt=sum(bad((Z[i],Z[j],Z[k])) for i,j,k in itertools.combinations(range(n),3)) if m<=12 else -1
        print(f,'keys',len(cache),'errors',e,'bad by rule',cnt,'exact',len(bd),flush=True)
