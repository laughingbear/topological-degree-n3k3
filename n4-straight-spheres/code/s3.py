from s2 import *
import random
def closing(X,fr,m):
    """which corners see all free triangles from inside (sign >=0)"""
    out={}
    vs=sorted({v for f in fr for v in f}|set())
    for v in [('B',1),('C',1),('B',2),('C',2),('B',m),('C',m)]+[('A',i) for i in range(-m,m+1) if ('A',i) in vs]:
        s=[orient(X,(v,)+f) for f in fr]; out[v]=(s.count(-1),s.count(0),s.count(1))
    return out
if __name__=="__main__":
    for m in range(3,9):
        X,t,fr=core(m); c=closing(X,fr,m)
        print(m,len(t),len(fr),{f"{a}{b}":v for (a,b),v in c.items()})
