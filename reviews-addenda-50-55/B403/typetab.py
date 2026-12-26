# independent type table by enumeration of all 2^15 sign choices of determinants
import itertools
from shapes import psign
C=list(itertools.combinations(range(6),4));ix={c:i for i,c in enumerate(C)}
V=[]
for A in itertools.combinations(range(6),2):
    d,e,f,h=[x for x in range(6) if x not in A]
    q=[]
    for (x,y,sg) in (((d,e),(f,h),1),((d,f),(e,h),-1),((d,h),(e,f),1)):
        q.append((ix[tuple(sorted(A+x))],ix[tuple(sorted(A+y))],sg*psign(A+x)*psign(A+y)))
    V.append(q)
def lam(ch,S,i): # g=+1 for base ordered p,q,a,b,c,d
    return (-1)**i*psign(S)*ch[ix[tuple(sorted(S[:i]+S[i+1:]))]]*psign(S[:i]+S[i+1:])
F=[(2,3,4),(2,4,5),(2,3,5),(3,4,5)]
out=set()
for ch in itertools.product((1,-1),repeat=15):
    if any(len({ch[a]*ch[b]*s for a,b,s in q})==1 for q in V): continue
    if any(sum(lam(ch,(v,2,3,4,5),i)>0 for i in range(5))%2==0 for v in(0,1)): continue
    def side(t,x,y):
        S=(0,1)+t; z=[c for c in t if c not in(x,y)][0]; return lam(ch,S,S.index(z))
    s=[side(F[0],2,3),side(F[0],2,4),side(F[0],3,4),side(F[2],3,5),side(F[1],2,5),side(F[1],4,5)]
    assert side(F[1],2,4)==-s[1] and side(F[3],3,5)==-s[3] and side(F[2],2,3)==s[0] and side(F[2],2,5)==s[4]
    x=0
    for b in s: x=x*2+(b<0)
    g=0
    for f,t in enumerate(F):
        S=(0,1)+t; g|=(lam(ch,S,1)<0)<<(2*f); g|=(lam(ch,S,0)<0)<<(2*f+1)
    out.add(x*256+g)
print(len(out)); open('types.txt','w').write(' '.join(map(str,sorted(out))))
