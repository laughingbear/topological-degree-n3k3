# table of zeros and fixed signs, and all relations, at random real vectors of the class (also strongly bent, unequal signs)
from chk import *
rnd=random.Random(563);r=lambda s=1:F(rnd.randint(-10**6,10**6),10**6)*s
for bent in(0,1):
    m=Model(3,2,bent);G=m.gp(9);seen={}
    for tr in range(25):
        while 1:
            A=[(F(1),r(3)*bent,r(5),r(5),r(5)) for _ in range(3)];B=[(r(3)*bent,F(1),r(5),r(5),r(5)) for _ in range(3)];X=[(F(1),F(1),r(5),r(5)-rnd.choice([0,5,20]),r(5)) for _ in range(3)]
            if not all(a[1]<1 and b[0]<1 and a[1]*b[0]<1 for a in A for b in B):continue
            # DIR by hand: L=Ap+Bq-w increases in the fourth coordinate
            if all((1-b[0])*a[3]+(1-a[1])*b[3]-(1-a[1]*b[0])*x[3]>0 for a in A for b in B for x in X):break
        V=A+B+X+helpers(sorted([r(3),r(3)]));val,err=chirotope(m,V)
        assert not err,err[:3]
        for c in G:assert any(val[abs(l)]==(1 if l>0 else -1) for l in c)
        for k,z in val.items():seen.setdefault(k,set()).add(z)
    one=[(m.key[k],z) for k,z in seen.items() if len(z)==1]
    print('bent' if bent else 'straight','variables',len(m.key)-1,'relations',m.ngp,'clauses',len(G),'25 random classes: table exact, all relations hold. variables with one sign only:',len(one),[(''.join(m.kind[e] for e in k if e!='minor'),z) for k,z in one][:40],flush=True)
