from sympy import *
q,b,c,P,R,a,x1,x2=symbols('q b c P R a c1 b1',positive=True)
B=Matrix([[1,-P,0,b]]);B2=Matrix([[1,-P-1,0,q**2*b]]);B0=Matrix([[1,-P+1,0,b/q**2]])
C=Matrix([[1,R,c,0]]);C2=Matrix([[1,R+1,q**2*c,0]]);C0=Matrix([[1,R-1,c/q**2,0]])
A=Matrix([[0,0,1,a]]);p=Matrix([[1,0,x1,x2]])
D=lambda *r:Matrix.vstack(*r).det()
F=lambda v:D(v,B,B2,C); G=lambda v:D(v,C,C2,B)
db=(q**2-1)*b;dc=(q**2-1)*c
Z=lambda e:print(simplify(expand(e))==0)
Z(D(B,B2,C,C2)-(-b*dc+db*((P+R)*dc-c)))
Z(F(C2)-c*db*(2-(q**2-1)*(P+R))); Z(F(C0)+c*db*(1+1/q**2-(1-1/q**2)*(P+R))); Z(F(A)-(b-db*(P+R)+a*c))
Z(G(B2)-b*dc*(2-(q**2-1)*(P+R))); Z(G(B0)-b*dc*(-1-1/q**2+(1-1/q**2)*(P+R))); Z(G(A)-(b+a*(c-dc*(P+R))))
Z(F(p)-(db*(P*c-(P+R)*x1)-(c-x1)*b+x2*c)); Z(G(p)-(dc*(R*b-(P+R)*x2)-(b-x2)*c+x1*b))
Z(F(p).subs({c:x1})-x1*(x2-R*db)); Z(G(p).subs({b:x2})-x2*(x1-P*dc.subs(b,x2)))
