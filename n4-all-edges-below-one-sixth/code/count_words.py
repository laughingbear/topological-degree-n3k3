from itertools import product
from fractions import Fraction as Fr
def canon(w):
    sw=w.translate(str.maketrans('PQ','QP')); best=None
    for x in (w,sw):
        for y in (x,x[::-1]):
            for i in range(len(y)):
                z=y[i:]+y[:i]
                if best is None or z<best: best=z
    return best
for k in range(4,13):
    S=set(); ok=0; worst=None; allw=set()
    for t in product('OPQ',repeat=k):
        w=''.join(t); good=True;a=c=0
        for i in range(k):
            x,y=w[i],w[(i+1)%k]
            if x==y and x!='O': good=False;break
            if x!='O' and y!='O': a+=1
            if x==y=='O': c+=1
            if x!='O' and w[i-1]=='O' and y=='O': good=False;break
        if not good: continue
        b=k-a-c; psi=1-Fr(a,12)-Fr(c,4)-Fr(5*b,48)
        cw=canon(w); allw.add(cw)
        if psi>=0: S.add(cw)
        elif worst is None or psi>worst: worst=psi
    print(k,len(allw),len(S),worst,sorted(S) if len(S)<12 else '')
