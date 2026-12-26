# B448 item 8: exact whole-number test of the remark on dimension five
import itertools as it
from fractions import Fraction as Fr
from math import gcd
def rank_null(M):
    M=[[Fr(x) for x in r] for r in M];n=len(M[0]);piv=[];r=0
    for c in range(n):
        p=next((k for k in range(r,len(M)) if M[k][c]!=0),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r];q=M[r][c];M[r]=[x/q for x in M[r]]
        for k in range(len(M)):
            if k!=r and M[k][c]!=0:
                q=M[k][c];M[k]=[x-q*y for x,y in zip(M[k],M[r])]
        piv.append(c);r+=1
        if r==len(M):break
    fr=[c for c in range(n) if c not in piv]
    if len(fr)!=1:return len(piv),None
    v=[Fr(0)]*n;v[fr[0]]=Fr(1)
    for k,c in enumerate(piv):v[c]=-M[k][fr[0]]
    return len(piv),v
for m in range(1,31):
    P=[(x,x**3) for x in range(-m,m+1)];n=len(P);Q=[(x*x,x*y,y*y,x,y,1) for x,y in P]
    lines={}
    for i,j in it.combinations(range(n),2):
        (x,y),(u,v)=P[i],P[j];a,b=y-v,u-x;c=-(a*x+b*y);g=gcd(gcd(a,b),c);a,b,c=a//g,b//g,c//g
        if (a,b,c)<(0,0,0):a,b,c=-a,-b,-c
        lines.setdefault((a,b,c),set()).update((i,j))
    L={k:frozenset(s) for k,s in lines.items() if len(s)==3}
    assert max(map(len,lines.values()))<=3
    for (a,b,c),s in L.items():
        w=(a*a,2*a*b,b*b,2*a*c,2*b*c,c*c)
        val=[sum(p*q for p,q in zip(w,z)) for z in Q]
        assert all((val[i]==0)==(i in s) and val[i]>=0 for i in range(n))
        assert rank_null([Q[i] for i in s])[0]==3            # affinely independent: a triangle
    for i,(x,y) in enumerate(P):                              # vertex: squared distance
        w=(1,0,1,-2*x,-2*y,x*x+y*y);assert [k for k in range(n) if sum(p*q for p,q in zip(w,Q[k]))==0]==[i]
    assert all(len(s&t)<=1 for s,t in it.combinations(L.values(),2))
    rk=rank_null(Q)[0]
    assert len(L)==(m*m+1)//2, (m,len(L))
    msg=''
    if 3<=m<=5: # separate way: all facets by brute force, face = intersection of facets
        F=set()
        for five in it.combinations(range(n),5):
            r,v=rank_null([Q[i] for i in five])
            if v is None:continue
            val=[sum(p*q for p,q in zip(v,z)) for z in Q]
            if min(val)>=0 or max(val)<=0:F.add(frozenset(i for i in range(n) if val[i]==0))
        def closure(s):
            T=[f for f in F if s<=f]
            return frozenset.intersection(*T) if T else None
        assert all(closure(s)==s for s in L.values()) and all(closure(frozenset([i]))=={i} for i in range(n))
        msg=f' facets by brute force {len(F)}, all triangles are intersections of facets'
    if m<=6 or m%10==0:print(f'm={m} n={n} dim={rk-1} lines with exactly 3 points={len(L)} n^2/8={n*n/8}{msg}')
print('all m = 1..30 ok')
