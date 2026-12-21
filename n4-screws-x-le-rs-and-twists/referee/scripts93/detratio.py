import sympy as sp, random, mpmath
mpmath.mp.dps=40
exec(open('detformula.py').read().split("diff=")[0])
for norm in (True,False):
    Mn=sp.Matrix([p(tt,norm) for tt in t]).T; dn=Mn.det()
    f=sp.lambdify((g,x0)+t,dn,'mpmath'); h=sp.lambdify((g,x0)+t,D,'mpmath')
    r=set()
    for _ in range(300):
        v=[mpmath.mpf(random.uniform(-3,3)) for _ in range(6)]
        r.add(mpmath.nstr(f(*v)/h(*v),15))
    print('normalised' if norm else 'unnormalised','ratio det/D values:',r)
    print(' exact: ',sp.simplify(sp.expand(sp.expand_trig(dn-(sp.Rational(-1,2) if norm else -2)*D))))
