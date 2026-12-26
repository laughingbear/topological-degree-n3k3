import sys,json
from cyc import cyc
for V in map(int,sys.argv[1:]):
    X=json.load(open(f"mine{V}.json"));T=[6*x//V for x in cyc(V)];S=[0]*len(T);H=[]
    assert len(X)==(V-1)//2 and all(6*x%V==0 for x in cyc(V))
    for p in X:
        n=len(p);assert n==V-2;h=0
        for a in range(n):
            for b in range(a+1,n):
                (x,y),(u,w)=p[a],p[b];d=[(u-x)*(q-y)-(w-y)*(r-x) for k,(r,q) in enumerate(p) if k not in(a,b)]
                assert 0 not in d;l=sum(z>0 for z in d);j=min(l,n-2-l);S[j]+=1;h+=j==0
        H.append(h)
    print(V,"EQUAL",S==T,"no hull 4",4 not in H,sorted(H))
