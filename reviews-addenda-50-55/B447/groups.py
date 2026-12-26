import itertools as I,random
# Lemma GP by brute force on S3, Z2^2, Z3: gluing any two points gives two members with a common pair, or a degenerate member
def test(G,mul,name):
    P=[(t,g) for t in 'abc' for g in G];M=[(('a',mul(x,y)),('b',x),('c',y)) for x in G for y in G]
    for p,q in I.combinations(P,2):
        r=lambda z:p if z==q else z
        N=[frozenset(map(r,m)) for m in M]
        assert any(len(n)<3 for n in N) or any(len(A&B)>=2 for A,B in I.combinations(N,2)),(p,q)
    print(name,'GP ok')
S3=list(I.permutations(range(3)));test(S3,lambda x,y:tuple(x[i] for i in y),'S3')
test([(0,0),(0,1),(1,0),(1,1)],lambda x,y:(x[0]^y[0],x[1]^y[1]),'Z2^2');test(range(3),lambda x,y:(x+y)%3,'Z3');test(range(2),lambda x,y:(x+y)%2,'Z2')
# Case 1, 2, 3 names
for M in range(2,8):
    k=2*M+2
    for K in range(k,k+6):
        d={}
        for x in range(M):
            for y in range(M):
                assert d.setdefault((x+y)%K,(x+1)-(M-y))==(x+1)-(M-y)
        assert len(set(d.values()))==len(d)==2*M-1
rng=random.Random(1);S=[(0,0),(0,1),(1,0),(1,1)]
def cnt(p,m=7):
    while 1:
        W=[rng.choice(S+['P','Q']) for _ in range(m)]
        if 'P' in W and 'Q' in W:break
    def pt(s,t):
        w=[s if c=='P' else t if c=='Q' else c for c in W];return tuple(c[0] for c in w),tuple(c[1] for c in w)
    lab={};rows={};cols={};sg=1 if p==2 else -1
    for s in S:
        for t in S:
            r,c=pt(s,t);l=tuple((a+sg*b)%p for a,b in zip(r,c))
            f=(lambda a,b:a^b) if p==2 else (lambda a,b:a-b)
            for D,key,val in((rows,(s[0],t[0]),r),(cols,(s[1],t[1]),c),(lab,(f(s[0],s[1]),f(t[0],t[1])),l)):
                assert D.setdefault(key,val)==val
    assert len(set(rows.values()))==4==len(set(cols.values()));assert len(lab)==len(set(lab.values()))
    return len(lab)
for p in(2,3,5,7):print(p,{cnt(p) for _ in range(300)})
