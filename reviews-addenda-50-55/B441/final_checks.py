from fractions import Fraction as Fr
import random
from circ import circle
# patch example: v = origin of 3-space (0,0,0,1); in each half-plane coordinates (r,z)
E={'H12':((10,11),(11,-13),(41,3),'a1a2 b3'),'H23':((12,17),(13,-19),(43,-5),'b1b2 c3'),'H31':((9,23),(14,-29),(37,2),'c1c2 a3')}
for k,(p,r,u,n) in E.items():
    # point (1-s)p+s r = t*u
    (a,b),(c,d),(e,f)=p,r,u
    # a+s(c-a)=t e ; b+s(d-b)=t f
    D=(c-a)*(-f)-(-e)*(d-b);s=Fr((-a)*(-f)-(-e)*(-b),D);t=Fr((c-a)*(-b)-(d-b)*(-a),D)
    assert a+s*(c-a)==t*e and b+s*(d-b)==t*f and 0<s<1 and 0<t<1
    print(k,n,'edge point s=',s,' = t*vertex, t=',t)
r=random.Random(3);bad=0;N=0
for _ in range(300):
    m=r.choice((8,20,30));M=r.choice((0,1,5));q=4*(m+M)
    i=2*r.randrange(-(m//2)+2,m//2-1);rows=[k for k in range(1,m+1) if 1<=k+i<=m]
    if len(rows)<3:continue
    d,b,R=sorted(r.sample(rows,3));A=[a for a in range(1,m+1) if (a-b)%2==0 and a-b<i]
    if not A:continue
    a=r.choice(A);mem=[(R+i,R),(d+i,d),(a,b)];ray={};T=[]
    for x,y in mem:
        h=x-y;ray['A',h]=(0,0,1,q**(2*h)) if h>=0 else (0,0,q**(-2*h),1);ray['B',x]=(q,-(M+x)*q,0,q**(2*x));ray['C',y]=(1,M+y,q**(2*y),0)
        T.append((('A',h),('B',x),('C',y)))
    N+=1;bad+=not circle(T,ray,True)
print('Lemma L exact cases',N,'failures',bad)
