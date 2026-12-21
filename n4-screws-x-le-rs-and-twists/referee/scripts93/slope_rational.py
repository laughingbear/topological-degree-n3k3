# exact rational check of slope identity with u=tan(f1/2), v=tan(f2/2)
import sympy as sp
tau,u,v=sp.symbols('tau u v',positive=True)
slope=(v/(1+tau**2*v**2))/(u/(1+tau**2*u**2))            # d(atan(tau v))/d(atan(tau u))
M=(2*v/(1+v**2))/(2*u/(1+u**2))                           # sin f2/sin f1
z2=(1+tau**2*u**2)/(1+u**2); w2=(1+tau**2*v**2)/(1+v**2) # |z|^2,|w|^2 of the chord (cos^2+tau^2 sin^2)
print('slope - M*|z|^2/|w|^2 =',sp.simplify(slope-M*z2/w2))
