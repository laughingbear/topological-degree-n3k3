import sympy as sp
exec(open('detformula.py').read().split("diff=")[0])
for norm,c in ((False,2),(True,sp.Rational(1,2))):
    dn=sp.Matrix([p(tt,norm) for tt in t]).T.det()
    e=sp.expand(sp.expand_trig(sp.expand(sp.fu(dn-c*D))))
    print('norm' if norm else 'unnorm','det -',c,'*D ->',sp.simplify(sp.trigsimp(e)))
    # robust: rewrite in exponentials
    print('   exp form ->',sp.simplify(sp.expand((dn-c*D).rewrite(sp.exp))))
