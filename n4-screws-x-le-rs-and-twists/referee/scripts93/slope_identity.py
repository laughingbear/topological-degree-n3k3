# Theorem C: exact check dbeta/dalpha = (sin f2/sin f1) * |z|^2/|w|^2 on the chord, tan a = tau tan(f1/2), tan b = tau tan(f2/2)
import sympy as sp
tau,f1,f2=sp.symbols('tau f1 f2',positive=True)
al=sp.atan(tau*sp.tan(f1/2)); be=sp.atan(tau*sp.tan(f2/2))
slope=sp.diff(be,tau)/sp.diff(al,tau)
# chord point between e^{-i f/2} and e^{i f/2} at parameter tau: cos(f/2) + i tau sin(f/2); |.|^2:
z2=sp.cos(f1/2)**2+tau**2*sp.sin(f1/2)**2; w2=sp.cos(f2/2)**2+tau**2*sp.sin(f2/2)**2
print(sp.simplify(sp.expand_trig(slope-(sp.sin(f2)/sp.sin(f1))*z2/w2)))
# monotonicity of z2/w2 in tau^2: numerator of derivative
T=sp.symbols('T',positive=True)
q=(sp.cos(f1/2)**2+T*sp.sin(f1/2)**2)/(sp.cos(f2/2)**2+T*sp.sin(f2/2)**2)
num=sp.simplify(sp.numer(sp.together(sp.diff(q,T))))
print('d/d(tau^2) numerator:',sp.factor(sp.simplify(sp.trigsimp(num))), ' check vs sin((f1-f2)/2) sin((f1+f2)/2):',
      sp.simplify(sp.expand_trig(num - sp.sin((f1-f2)/2)*sp.sin((f1+f2)/2))))
import random, mpmath
mpmath.mp.dps=40
f=sp.lambdify((tau,f1,f2),slope-(sp.sin(f2)/sp.sin(f1))*z2/w2,'mpmath')
print('max abs residual over 1000 random (tau in[-1,1], f1,f2 in (0,pi)):',max(abs(f(mpmath.mpf(random.uniform(-1,1)),mpmath.mpf(random.uniform(.01,3.13)),mpmath.mpf(random.uniform(.01,3.13)))) for _ in range(1000)))
e=sp.simplify((slope-(sp.sin(f2)/sp.sin(f1))*z2/w2).rewrite(sp.tan).subs({f1:2*sp.atan(sp.Symbol('u',positive=True)),f2:2*sp.atan(sp.Symbol('v',positive=True))}))
print('rational form (f=2 atan u):',sp.simplify(sp.factor(sp.expand_trig(e))))
