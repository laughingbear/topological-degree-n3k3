from fractions import Fraction as Fr
from math import comb
def B(n): return Fr({3:1,4:2}.get(n,0)) or Fr((n-1)*(n-2),4)
g=lambda n,m:Fr(comb(m,2)+comb(n-m,2),2)
def H(n,V,i): l=min(i,n-i);return comb(V-n-1+l,l)
A3=lambda n,V:sum(H(n,V,i)*(Fr(1,2)-g(n,i)/(4*B(n))) for i in range(n+1))
ks=[]
for n in range(3,300):
    r=n//2;mu=min(g(n,m) for m in range(n+1));assert mu==(Fr(r*(r-1),2) if n%2==0 else Fr(r*r,2))
    assert max(g(n,m) for m in range(1,n))==g(n,1)==Fr((n-1)*(n-2),4)
    A=Fr(n*(n-1),4)-mu; assert (g(n,1)<=A and B(n)==A) if n<5 else (g(n,1)-A==mu-Fr(n-1,2)>=0 and B(n)==g(n,1))
    k=(1-mu/(2*B(n)))/2; ks.append(k); assert k==(Fr(3,8) if n<5 else Fr(3*r-2,4*(2*r-1))) and (n<5 or k==Fr(3,8)-Fr(1,8*(2*r-1))<Fr(3,8))
    assert all(Fr(1,2)-g(n,i)/(4*B(n))>=Fr(1,12) for i in range(n+1))
    if n<60:
        for V in range(n+1,n+15): assert A3(n,V+1)>=A3(n,V)
        # known values quoted in the text: V=n+1:1, n+2:1, n+3: floor(n/2)+1, n+4: floor((3n+4)/4)
        for V,kn in((n+1,1),(n+2,1),(n+3,n//2+1),(n+4,(3*n+4)//4)): assert A3(n,V)>=kn,(n,V,A3(n,V),kn)
print([str(x) for x in ks[:6]])
for V in range(6,60):
    if V>5: assert A3(4,V)==Fr(3*V*V-11*V,16) and A3(3,V)==Fr(3*V-8,4) and A3(5,V)==Fr(2*V*V-15*V+26,6)
print('n=5 V=6..10 A3',[float(A3(5,V)) for V in range(6,11)],'B',[(5*V*V-40*V+76)/16 for V in range(6,11)])
print('A3 at V=n+4 minus known, n=3..8',[float(A3(n,n+4)-(3*n+4)//4) for n in range(3,9)])
print('A3 at V=n+3 minus known',[float(A3(n,n+3)-n//2-1) for n in range(3,9)])
kD1=lambda k:1; kD2=lambda k:k//2+1; kD3=lambda k:(3*k+4)//4
print('table',[1,kD1(5),kD2(5),kD3(5),8])
fam=lambda m,n:(m-1)*(m-3)//8+n*(m-3)+n*(n-1)
for V in (101,1001,5001): print('C best',V,max((fam(m,n)/V**2,m/V,n/V) for n in range(V//3) for m in [V-2-3*n] if m>=5 and m%2 and n<=m))
