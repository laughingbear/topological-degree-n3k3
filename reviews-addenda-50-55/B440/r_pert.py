# is the cancelling identity stable when the corners are moved a little? (exact fractions)
import random
from fractions import Fraction as Fr
from r_sph import sphere,folds,seven,kernel,places
def det(M):
    M=[list(map(Fr,r)) for r in M];d=Fr(1)
    for k in range(4):
        p=next((i for i in range(k,4) if M[i][k]!=0),None)
        if p is None: return Fr(0)
        if p!=k: M[k],M[p]=M[p],M[k];d=-d
        d*=M[k][k]
        for i in range(k+1,4):
            f=M[i][k]/M[k][k];M[i]=[a-f*b for a,b in zip(M[i],M[k])]
    return d
def rel(X,s,x,y):
    f=[x,y]+list(s);c=[(-1)**i*det([X[v] for j,v in enumerate(f) if j!=i]) for i in range(5)]
    if c[0]<0:c=[-a for a in c]
    assert c[0]>0 and c[1]>0
    return dict(zip(f,c))
random.seed(1);q,X,K=sphere(6,1);adj=folds(X,K)
e=lambda:1+Fr(random.randint(-99,99),10**60)
for mode in ('general: every coordinate, zeros too','kept: A on the plane w=s=0, B in x=0, C in z=0'):
    Y={}
    for v,p in X.items():
        mx=min(abs(a) for a in p if a)
        Y[v]=tuple(Fr(a)*e() if a else (Fr(random.randint(-99,99),10**60)*mx if mode[0]=='g' else Fr(0)) for a in p)
    for j,k in places(6):
        rows=[rel(Y,s,*adj[frozenset(s)]) for s,o in seven(j,k)]
        ker=kernel(rows);print(mode,(j,k),'kernel dim',len(ker),[('all one sign' if all(a>0 for a in t) or all(a<0 for a in t) else 'mixed') for t in ker])
