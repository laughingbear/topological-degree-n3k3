# exact whole weights from six multipliers: weights.py l1 .. l6 > file ; F*den = const + sum
import sys
from fractions import Fraction as Q
from math import lcm
def w(l):
    l1,l2,l3,l4,l5,l6=l
    return [l5,Q(0),l1+l6,-l1,l2,l3,-3*l3-l5-2*l6,-3*l4-l5/2,l4,-3*l2+l5/2+4*l6,l5/4+Q(3,2)*l6]
if __name__=='__main__':
    x=w([Q(a) for a in sys.argv[1:7]]); d=lcm(*[a.denominator for a in x]); print(*[int(a*d) for a in x]); print('den',d,file=sys.stderr)
