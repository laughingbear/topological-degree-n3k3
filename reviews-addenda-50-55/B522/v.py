from t import *
# never-parallel reading: in the page's own example det is never 0
for k,m in [(4,4),(12,12)]:
    P=[(1,-2*j,j*j) for j in range(-k,k+1) if j%2==0]; Q=[(1,-2*j,j*j) for j in range(-k,k+1) if j%2]
    X=[]
    for i in range(m):
        s=F(2*i-m+1,2*m); X.append(((1-s/2)/(1+s/2),(0,0,(s*s/4)/(1+s/2))))
    D=[det(N(p,q,X[i]),N(p,q,X[j])) for p in P for q in Q for i in range(m) for j in range(i)]
    f=[(X[j][0]-X[i][0])*det(p,q) for p in P for q in Q for i in range(m) for j in range(i)]
    print(k,"zeros",D.count(0),"pos",sum(d>0 for d in D),"neg",sum(d<0 for d in D),"formula ok",D==f)
random.seed(9);R=random.randint
bad=n=eq=0
for _ in range(4000):
    P=[(R(1,30),R(1,30),R(-9,9)) for _ in range(5)];Q=[(R(1,30),-R(1,30),R(-9,9)) for _ in range(5)]
    X=[(F(R(1,6),R(1,6)),(0,0,R(-9,9))) for _ in range(5)]
    X=list(dict.fromkeys(X)); C=[curve(P,Q,x) for x in X]
    for i in range(len(X)):
        for j in range(i):
            ms,co=meets(C[i],C[j]);n+=1
            if X[i][0]==X[j][0]: eq+=1; bad+= len(ms)>0 or co
            else: bad+= len(ms)!=1 or co
    bad+= arcs(C)>len(X)
print("PP(+): hub pairs",n,"equal t",eq,"bad",bad)
# (b)/(a): classes with constant t, general w: arcs<=2m-1 per class; and classes with K=3 t-values summed
b2=c=0;mx=0
for _ in range(1500):
    P=[(R(5,9),R(-9,9),R(-9,9)) for _ in range(5)];Q=[(R(5,9),R(-9,9),R(-9,9)) for _ in range(5)]
    t=F(R(1,9),R(1,9)); X=list({(t,(R(-3,4),R(-5,5),R(-9,9))) for _ in range(5)})
    C=[curve(P,Q,x) for x in X]; a=arcs(C); c+=1; b2+=a>2*len(X)-1; mx=max(mx,a-len(X))
print("constant-t classes",c,"arcs>2m-1:",b2,"max arcs-m",mx)
