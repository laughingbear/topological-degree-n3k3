from itertools import product
from fractions import Fraction as Fr
def words(k):
    out={}
    for t in product('OPQ',repeat=k):
        ok=True
        for i in range(k):
            a,b,c=t[i-1],t[i],t[(i+1)%k]
            if b!='O' and (a==b or c==b or (a=='O' and c=='O')): ok=False;break
        if not ok: continue
        s=''.join(t); im=[]
        for u in (s,s.translate(str.maketrans('PQ','QP'))):
            for v in (u,u[::-1]):
                im+= [v[i:]+v[:i] for i in range(k)]
        out[min(im)]=1
    return sorted(out)
def abc(w):
    k=len(w);a=c=0
    for i in range(k):
        x,y=w[i-1],w[i]
        if x==y=='O': c+=1
        elif x!='O' and y!='O': a+=1
    return a,k-a-c,c
def psi(w):
    a,b,c=abc(w); return 1-Fr(a,12)-Fr(c,4)-Fr(5,12)*Fr(b,4)
if __name__=='__main__':
    tot=[]
    for k in range(4,13):
        W=words(k); g=[w for w in W if psi(w)>=0]; n=[psi(w) for w in W if psi(w)<0]
        print(k,len(W),'psi>=0:',len(g),'largest negative',max(n) if n else None,'max psi',max(map(psi,W)))
        print('  ',g)
        if k==9: 
            H=[(abc(w)[0]+Fr(abc(w)[1],4),w) for w in W]
            print('  h>=5',[w for h,w in H if h>=5],len([1 for h,w in H if h>=5]),'max other',max(h for h,w in H if h<5))
        if k not in(4,6): tot+=g
    print(len(tot))
