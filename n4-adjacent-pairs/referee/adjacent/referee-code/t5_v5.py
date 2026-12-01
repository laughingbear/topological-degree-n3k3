# Theorem A is stated for "V odd". At V = 5 (b = 1) the claimed bound is 2b-2 = 0. Counterexample, exact:
from core import *
C = [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,-1,-1,-1]]
m = Map(C); assert m.ok
u = [3, 5, 7, 11]
d0 = raw_deg(C, u); d1 = raw_deg(twist(C, 0b00011), u)
print('V=5, C = e1,e2,e3,e4,-(e1+e2+e3+e4); deg C =', d0, ' deg C^(0,1) =', d1, ' S({0,1}) =', d0 - d1, ' via (A1):', m.S_order([0, 1]), m.S_order([1, 0]), ' claimed bound 2b-2 = 0')
T = Tab(m); print('all adjacent pairs, all twists: max |S| =', max(int(np.abs(T.S[T.Ns ^ mask((y, (y + 1) % 5))] - T.S).max()) for y in range(5)))
