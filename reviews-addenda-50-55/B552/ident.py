from sympy import *
al,be,si,rh,x,tau=symbols('al be si rh x tau',positive=True)
z,e=symbols('z e'); p1,p2,q1,q2=symbols('p1 p2 q1 q2')
ka=1-be*si
up=Matrix([p1,p2]);uq=Matrix([q1,q2])
uP=(al*up+be*rh*uq)/ka; uQ=si*uP+rh*uq
print('u_P=al u_p+be u_Q:',simplify(uP-al*up-be*uQ).T)
s=symbols('s_p s_q s_P s_Q'); i=symbols('i_p i_q i_P i_Q')
u=dict(p=up,q=uq,P=uP,Q=uQ)
a=lambda c,t:s['pqPQ'.index(c)]*t-i['pqPQ'.index(c)]
d=lambda c:z*u[c][0]+e*u[c][1]-x*a(c,tau)
F=lambda t:si*a('P',t)+rh*a('q',t)-a('Q',t)
G=lambda t:al*a('p',t)+be*a('Q',t)-a('P',t)
H=lambda t:al*a('p',t)+be*rh*a('q',t)-ka*a('P',t)
S=be*d('Q')-d('P')
print([simplify(E) for E in (H(tau)-G(tau)-be*F(tau), si*d('P')+rh*d('q')-d('Q')+x*F(tau), al*d('p')+be*d('Q')-d('P')+x*G(tau),
 al*d('p')+be*rh*d('q')-ka*d('P')+x*H(tau), si*S+ka*d('Q')-rh*d('q')-x*F(tau), S+al*d('p')+x*G(tau))])
P=(al*a('p',tau)+be*rh*a('q',tau))/ka-a('P',tau)
Q=si*al/ka*a('p',tau)+(si*be*rh/ka+rh)*a('q',tau)-a('Q',tau)
print('Q coefficients right:',simplify(uQ-si*al/ka*up-(si*be*rh/ka+rh)*uq).T,' F1-(P-beQ), F2-(Q-siP):',simplify(G(tau)-P+be*Q),simplify(F(tau)-Q+si*P))
