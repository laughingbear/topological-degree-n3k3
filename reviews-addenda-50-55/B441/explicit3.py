import itertools
from rulecheck import bad,bad3
def fam(m,s):
    S=[(m-1,1),(m,2),(m-3,m-5),(m-2,m-4)]
    for i in range(4,m-3,2):S+=[(m-3,m-3-i),(m-2,m-2-i),(m-1,m-1-i)]
    S+=[(x,x) for x in range(1,m-4,2)]+[(m-4,m-4),(m-3,m-3)]
    for i in range(2,m-1,2):
        if i>s:S+=[(m-1-i,m-1),(m-i,m)]
        elif i==s:S+=[(m-3-i,m-3),(m-2-i,m-2),(m-1-i,m-1)]
        else:S+=[(m-3-i,m-3),(m-2-i,m-2)]
    return S
def anybad(S):
    for P in S:
        Q=[x for x in S if x[0]<P[0] and x[1]<P[1]]
        for a in Q:
            if a[0]-a[1]<P[0]-P[1]:
                for b in Q:
                    if b[0]-b[1]>=P[0]-P[1] and bad3(P,a,b):return P,a,b
    return None
if __name__=='__main__':
    for m in range(8,61,4 if False else 2):
        ok=[s for s in range(2,m-3,2) if len(set(fam(m,s)))==3*m-6 and anybad(fam(m,s)) is None]
        if m<20 or m%10==0:print(m,'good s',ok)
        assert ok or m<10,m
    # exact circle test, all triples, no rule used
    from fam import Tester
    for m in(12,16,20):
        s=[s for s in range(2,m-3,2) if anybad(fam(m,s)) is None][0];X=Tester(m,1,True);S=fam(m,s)
        print('exact m',m,'s',s,'size',len(S),'contradictory triples',sum(X.bad(t) for t in itertools.combinations(S,3)),flush=True)
