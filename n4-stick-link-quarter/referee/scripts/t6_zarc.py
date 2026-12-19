"""Fable's Z-arc: planar pentagram A, B-hat = (far, near, near, far) quadrilateral whose H-part is ray-segment-ray."""
import math
from geom import *
S = 1000
A = []
for k in range(5):
    t = 2*math.pi*(2*k)/5
    A.append((int(round(S*10*math.cos(t))) , int(round(S*10*math.sin(t))), (k % 2)*0 + [0, 1, -1, 2, -2][k]))  # nearly planar, generic
# B-hat (chart), eps = (-,+,+,-)
b1 = (3*S + 7, 5, 1*S)
b0 = (3*S + 7 + 11, 5 - 13, 3*S)          # ray from b1 away from b0 hits z=0 near (3S,0,0)?
b2 = (100*S, 17, -1*S)
b3 = (100*S + 97*S + 3, 17 + 29, -2*S)
Bh = [b0, b1, b2, b3]
eps = [-1, 1, 1, -1]
B4 = [smul(e, (1,) + b) for e, b in zip(eps, Bh)]
lk = lk_S3(lift(A), B4)
C, K = wedge_counts_R3(A, Bh)
X = [sum(C[i][j] for i in range(5)) for j in range(4)]
w01 = winding_line(A, b0, b1); w23 = winding_line(A, b2, b3)
print("lk(A,B) on S^3 =", lk, " X_j =", X, " w(e01) =", w01, " w(e23) =", w23,
      " formula 1/2(X1+X2) - 1/2(w01+w23) =", (X[1]+X[2]-w01-w23)/2)
# where do the rays cross z=0?
def zcross(p, d):
    t = -p[2]/d[2]; return (p[0]+t*d[0], p[1]+t*d[1])
print("ray1 crosses plane at", zcross(b1, sub(b1, b0)), " ray2 at", zcross(b2, sub(b2, b3)))
