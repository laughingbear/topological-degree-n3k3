# B517: exact integer checks. (A) Lemma 3 exhaustively; (B) N3: members for pairs (1,0),(0,1),(-1,-1) = facets of
# {v: <p+q+w,v> >= 0 for all p,q,w}; largest linear family against k+l+m-3
import random,itertools as I,time
def bad(w):
    L=len(w)
    return any(w[a]==w[c]!=w[b]==w[d] for a,b,c,d in I.combinations(range(L),4))
for n in (2,3,4):
    m=0
    for L in range(2,9):
        for w in I.product(range(n),repeat=L):
            c=sum(w[i]!=w[i-1] for i in range(L))
            if c>m and not bad(w): m=c
    print("Lemma3 letters",n,"max changes",m,"bound",2*n-2)
cr=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def facets(S):  # S: label->vector; returns labels that are extreme rays of cone(S) (generic), pointed
    ks=list(S); ok=set()
    for a,b in I.combinations(ks,2):
        c=cr(S[a],S[b])
        if c==(0,0,0): continue
        s=[dot(c,S[k]) for k in ks if k!=a and k!=b]
        if all(x>0 for x in s) or all(x<0 for x in s): ok|={a,b}
    return ok
def maxfam(T):
    T=list(T); best=0
    def rec(i,ch):
        nonlocal best
        best=max(best,len(ch))
        if len(ch)+len(T)-i<=best: return
        for j in range(i,len(T)):
            if all(sum(x==y for x,y in zip(T[j],c))<2 for c in ch): rec(j+1,ch+[T[j]])
    rec(0,[]); return best
random.seed(5); t0=time.time(); res={}
sizes=[(2,2,2),(2,2,3),(3,3,3),(2,3,4),(4,4,4)]
while time.time()-t0<100:
    k=random.choice(sizes); r=random.choice((20,300,3000))
    G=[[(random.randint(-r,r),random.randint(-r,r),random.randint(0,r)) for _ in range(s)] for s in k]
    S={(i,j,l):tuple(map(sum,zip(G[0][i],G[1][j],G[2][l]))) for i in range(k[0]) for j in range(k[1]) for l in range(k[2])}
    f=facets(S); m=maxfam(f); c=res.get(k,(0,0)); res[k]=(c[0]+1,max(c[1],m)); assert m<=sum(k)-3
for k in res: print(k,"runs,largest family",res[k],"bound",sum(k)-3)
