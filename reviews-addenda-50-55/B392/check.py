# COLD READER B392: own exact checker (fractions only). Does not import any project code.
import json, sys, glob
from fractions import Fraction as F
from itertools import combinations
INF = None
def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def check(path, verbose=True):
    d = json.load(open(path))
    m = d['m']; z = [(F(x),F(y)) for x,y in d['z']]
    assert len(z)==m
    if 't' in d:   # heights (1-theta) s + theta t, 0<theta<1  ->  s + theta (t-s)
        s=[F(x) for x in d['s']]; dd=[F(t)-F(x) for x,t in zip(d['s'],d['t'])]; lo0,hi0=F(0),F(1)
    else:
        s=[F(x) for x in d['s']]; dd=[F(x) for x in d['d']]; lo0,hi0=INF,INF
    fam=[tuple(sorted(x)) for x in d['family']]
    # 1 strict convexity in the listed cyclic order: all triples i<j<k one orientation, non-zero
    signs=set()
    for i,j,k in combinations(range(m),3):
        o=orient(z[i],z[j],z[k]); signs.add((o>0)-(o<0))
    conv = (signs=={1} or signs=={-1})
    # 2 members distinct, real triples, no two share two corners
    ok_tri = all(len(set(t))==3 and 0<=t[0] and t[2]<m for t in fam) and len(set(fam))==len(fam)
    pairs={}
    share=[]
    for t in fam:
        for e in combinations(t,2):
            if e in pairs: share.append((pairs[e],t,e))
            pairs[e]=t
    # 3 interval of times for each member
    ivs=[]; allok=True
    for (a,b,c) in fam:
        den=orient(z[a],z[b],z[c])
        lo,hi=lo0,hi0; good=True
        for p in range(m):
            if p in (a,b,c): continue
            la=orient(z[p],z[b],z[c])/den; lb=orient(z[a],z[p],z[c])/den; lc=orient(z[a],z[b],z[p])/den
            assert la+lb+lc==1
            A = s[p]-(la*s[a]+lb*s[b]+lc*s[c])      # need A + theta*B > 0
            B = dd[p]-(la*dd[a]+lb*dd[b]+lc*dd[c])
            if B==0:
                if A<=0: good=False
            elif B>0:
                x=-A/B
                if lo is INF or x>lo: lo=x
            else:
                x=-A/B
                if hi is INF or x<hi: hi=x
        if good and lo is not INF and hi is not INF and not lo<hi: good=False
        ivs.append((lo,hi,good)); allok &= good
    # 4 if the file lists times, test them too
    tok=None
    if 'times' in d:
        tok=True
        for (lo,hi,g),ts in zip(ivs,d['times']):
            th=F(ts)
            if not g or (lo is not INF and not lo<th) or (hi is not INF and not th<hi): tok=False
    res=dict(file=path,m=m,k=len(fam),convex=conv,triples_ok=ok_tri,shared_pairs=len(share),all_members_lower=allok,listed_times_ok=tok,
             sides_in_members=sum(1 for t in fam for e in combinations(t,2) if (e[1]-e[0])%m in (1,m-1)))
    res['VALID']= conv and ok_tri and not share and allok
    if verbose:
        print(res)
    return res, ivs, fam
if __name__=='__main__':
    for p in sys.argv[1:]:
        r,ivs,fam=check(p)
        if '-v' in sys.argv: 
            for t,(lo,hi,g) in zip(fam,ivs): print('  ',t, None if lo is None else float(lo), None if hi is None else float(hi), g)
