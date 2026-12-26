import sympy as s
q,P,R=s.symbols('q P R'); S=P+R
V=dict(a=(0,0,1,1),a1=(0,0,1,q**-4),b=(1,-P,0,1/q),b2=(1,-P-3,0,q**5),c=(1,R,1,0),c1=(1,R+2,q**4,0),c2=(1,R+3,q**6,0))
names=list(V); M={k:s.Matrix(v) for k,v in V.items()}
D1=S*(q**6-1)/(q+1)-3; D2=(S+2)*(q**2-q)-1
def rel(face,p,r):
    A=s.Matrix.hstack(M[r],*[-M[f] for f in face]); z=(A.adjugate()*(-M[p]))/A.det()
    d={n:0 for n in names}; d[p]=1; d[r]=s.factor(z[0])
    for f,m in zip(face,z[1:]): d[f]=-s.factor(m)
    return d
R1=rel(('a','b','c'),'a1','b2');R2=rel(('a','b','c'),'c1','b2');R3=rel(('a1','b','c1'),'a','c2');R4=rel(('a','b2','c2'),'b','a1')
z=lambda e:s.cancel(s.together(e))==0
print("R1",z(R1['b2']-S*(q-1)*(q**2+1)/(q**3*D1)),"R2",z(R2['b2']-(S*(q**4-q**3+q**2-q)-2)/D1))
print("R3",z(R3['c2']-(q-1)*(q**2+1)*(S+2)/(q**3*D2)),"R4",z(R4['a1']-q**3*(3*q**6-(S+6)*(q-1)*(q**4+q**2+1))/((q-1)*(q**2+1)*(S+6))))
D=S*(q**6-1)/(q+1)+2*q**5-5*q**4+5*q**3-5*q**2+5*q-5
w=[1,3*(q-1)*(q**2+1)/(q**3*D),3*D2/((S+3)*D),(q-1)*(q**2+1)*(S+2)*(S+6)/(q**3*(S+3)*D)]
print("cancel",[z(sum(wi*r[n] for wi,r in zip(w,(R1,R2,R3,R4)))) for n in names])
t,u=s.symbols('t u')
f=lambda e:s.expand(s.cancel(e.subs(P,1+u-R)).subs(q,2+t))
for nm,e in (("D",D),("D1",D1),("D2",D2),("R2num",S*(q**4-q**3+q**2-q)-2)): print(nm,"S=1+u,q=2+t:",f(e))
print("q^5-..",s.expand(q**5-(q-1)*(q**4+q**2+1)))
