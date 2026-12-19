# leading-order LP with Lemma D octants: variables x,y,z,w,a,b,x2,y2,t1,t3 (side-lune splits)
from lp69 import *
def octs(le, ab, sa):
    # octant totals: D=2y-y2, -D'=y2-z, -D=x2-2x, D'=z-x2, T split t1,(x-y-t1), T' split t3,(x-y-t3)
    sa([{'y':2,'y2':-1},{'y2':1,'z':-1},{'x2':1,'x':-2},{'z':1,'x2':-1},{'sp1':1},{'x':1,'y':-1,'sp1':-1},{'sp3':1},{'x':1,'y':-1,'sp3':-1}], {'a':2})
def Za(C):  # |s+|,|s-| <= C b
    return lambda le, ab, sa: (ab({'z':1,'x2':-1},{'b':C}), ab({'y2':1,'z':-1},{'b':C}))
def Zb(le, ab, sa): le({'x2':1,'b':-1})
def Zb2(le, ab, sa): ab({'x2':1},{'b':1}); ab({'y2':1},{'b':1})
for name, ex in [('octants only', [octs]), ('octants + (Za) C=1', [octs, Za(1)]), ('octants + (Za) C=0 (no strip crossings at all)', [octs, Za(0)]),
                 ('octants + (Zb) x2<=b', [octs, Zb]), ('octants + |x2|,|y2|<=b', [octs, Zb2]), ('octants+(Za C=1)+(Zb)', [octs, Za(1), Zb])]:
    m, s = solve(ex); print(f'{name:50s} max x = {fr(m)} ({m:.5f})')
