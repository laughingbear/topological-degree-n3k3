from rule2 import *
import numpy as np
print('=====')
for s,v in sorted(C.items()):
    if v[1] and v[0]:
        # coordinates relative to second member u[1]
        f=lambda u:[u[0][0]-u[1][0],u[0][1]-u[1][1],u[2][0]-u[1][0],u[2][1]-u[1][1]]
        G=np.array([f(u) for u in v[0]]);Bd=np.array([f(u) for u in v[1]])
        sol=[]
        for c in itertools.product(range(-2,3),repeat=4):
            c=np.array(c)
            if (Bd@c).min()>(G@c).max(): sol.append((int(abs(c).sum()),c.tolist(),int((Bd@c).min()),int((G@c).max())))
        sol.sort(key=lambda x:x[0])
        print(s,len(G),len(Bd),sol[:4])
