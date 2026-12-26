# B392 second, different exact test (4x4 determinants; and count of all lower faces at the time = m-2)
import json,sys
from fractions import Fraction as F
from itertools import combinations
import check
def det(M):
    M=[r[:] for r in M]; n=len(M); d=F(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return F(0)
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            for c in range(i,n): M[r][c]-=f*M[i][c]
    return d
# convention: a=(0,0,0), b=(1,0,0), c=(0,1,0) counterclockwise, p=(0,0,1) above
ref=det([[F(0),F(0),F(0),F(1)],[F(1),F(0),F(0),F(1)],[F(0),F(1),F(0),F(1)],[F(0),F(0),F(1),F(1)]])
sgn = 1 if ref>0 else -1
for path in sys.argv[1:]:
    d=json.load(open(path)); m=d['m']; z=[(F(x),F(y)) for x,y in d['z']]
    s=[F(x) for x in d['s']]; dd=[F(x) for x in d['d']] if 'd' in d else [F(t)-F(x) for x,t in zip(d['s'],d['t'])]
    r,ivs,fam=check.check(path,verbose=False)
    allok=True; cnts=[]
    for t,(lo,hi,g) in zip(fam,ivs):
        if lo is None: lo=hi-1
        if hi is None: hi=lo+1
        th=(lo+hi)/2
        h=[s[i]+th*dd[i] for i in range(m)]
        def lower(a,b,c):
            o=check.orient(z[a],z[b],z[c]); o=1 if o>0 else -1
            return all(sgn*o*det([[z[i][0],z[i][1],h[i],F(1)] for i in (a,b,c,p)])>0 for p in range(m) if p not in (a,b,c))
        allok&=lower(*t)
        cnts.append(sum(1 for q in combinations(range(m),3) if lower(*q)))
    print(path.split('/')[-1],'members lower at the middle of their interval (determinant test):',allok,'| number of lower faces at those times:',sorted(set(cnts)),'expected',m-2)
