# EXACT 4 x m family (shift ansatz, diagonal G). Prints the data and runs every check the all-m proof needs.
import sys; sys.path.insert(0,'/home/claude/blitzB/h1/src')
from fractions import Fraction as Fr
import numpy as np
from exact4 import check, round_y, nullspace_exact
from diag import row_margin
lam=[Fr(2),Fr(3),Fr(4),Fr(9),Fr(11)]          # G = diag(lam); coordinate 2 (eigenvalue 4) is the free one
h=[Fr(1,12),Fr(2,3),Fr(1),Fr(17),Fr(9,2)]; c=[Fr(1)]*5
rows=[0,3,4,1]                                 # b_1 = e_0, b_2 = e_3, b_3 = e_4, b_4 = e_1
den=int(sys.argv[1]) if len(sys.argv)>1 else 100
lf=np.array([float(x) for x in lam]); hf=np.array([float(x) for x in h])
Y=[round_y(lam,c,h,rows,j,row_margin(lf,np.ones(5),hf,rows,j,T=10)[1],den) for j in range(1,5)]
from math import gcd
from functools import reduce
Y=[[v/reduce(gcd,[int(abs(x)) for x in y if x!=0]) for v in y] for y in Y]
for j,y in enumerate(Y,1): print('y_%d ='%j,[int(v) for v in y])
ok=check(lam,c,h,rows,Y)
# rank 3 of the corners e_r, c, G^(-j) h of t(j,0) (then of every t(j,k): apply G^(-k))
for j in range(1,5):
    r=rows[j-1]; M=[[Fr(int(l==r)) for l in range(5)],c,[h[l]*lam[l]**(-j) for l in range(5)]]
    rk=5-len(nullspace_exact(M)); print('row',j,'rank of corners',rk); ok&=(rk==3)
print('ALL CHECKS PASS' if ok else 'SOME CHECK FAILS')
