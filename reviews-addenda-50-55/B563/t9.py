# table of zeros and fixed signs for all 19 vectors (nine hubs), straight and bent, at random real vectors of the class
from chk import *
rnd=random.Random(99);r=lambda s=1:F(rnd.randint(-10**6,10**6),10**6)*s
for bent in(0,1):
    for _ in range(3):
        while 1:
            A=[(F(1),r(3)*bent,r(5),r(5),r(5)) for _ in range(3)];B=[(r(3)*bent,F(1),r(5),r(5),r(5)) for _ in range(3)];X=[(F(1),F(1),r(5),r(5)-20,r(5)) for _ in range(9)]
            if all(a[1]<1 and b[0]<1 and a[1]*b[0]<1 for a in A for b in B) and all((1-b[0])*a[3]+(1-a[1])*b[3]-(1-a[1]*b[0])*x[3]>0 for a in A for b in B for x in X):break
        m=Model(9,2,bent);val,err=chirotope(m,A+B+X+helpers(sorted([r(3),r(3)])));print('bent' if bent else 'straight','19 vectors, all 11628 determinants: differences from the table',len(err),flush=True)
