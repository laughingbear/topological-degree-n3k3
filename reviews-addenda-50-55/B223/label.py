# listed types that contain a ring side (0) with no fan triangle on it inside the tetrahedron: is the plus sign of p q c c' needed?
from nodetypes import *
F=faces(1); aff=[]; need=0
for k in rows:
    s=[i for i,xy in enumerate([(0,1),(1,2),(2,3),(3,0)]) if k[i]==0 and not any(e and set(xy)<=set(f) for f,e in zip(F,k[6:]))]
    if s:
        aff.append(k); poss=False
        for ch in it.product((1,2),repeat=len(s)):      # free sign, side not known to be on the ring
            kk=list(k)
            for i,c in zip(s,ch): kk[i]=c
            if run(tuple(kk),1): poss=True; break
        need+=poss
print('listed types with such a side',len(aff),'of',len(rows),'; possible as soon as that sign is free:',need)
