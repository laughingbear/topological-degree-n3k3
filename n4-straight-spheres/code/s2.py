# Look at the open border and look for few extra corners that close it to a complete straight fan
from s1 import *
from fractions import Fraction as Fr
def core(m,M=1,Q=None):
    X=build(m,M,Q); cells=defaultdict(list)
    for j in range(1,m):
        for k in range(1,m):
            cells[2*((j-k)//2)].append(pos(X,(('B',j),('B',j+1),('C',k),('C',k+1))))
    tets=[]
    for i,cs in sorted(cells.items()):
        for f,s in border(cs).items():
            if len(s)==1 and orient(X,(('A',i),)+f)*s[0]>0: tets.append(pos(X,(('A',i),)+f))
    fr=[(f if s[0]>0 else (f[1],f[0],f[2])) for f,s in border(tets).items() if len(s)==1]
    return X,tets,fr
if __name__=="__main__":
    m=6; X,tets,fr=core(m)
    print([(''.join(f"{a}{b} " for a,b in f)) for f in fr])
    q=4*(1+m)
    best=[]
    # p inside: candidates p=(1,s,x,z) plus A-part ; o=-p must see all free triangles from outside
    import itertools
    for s2 in range(-2*(m+3),2*(m+3)+1,3):
        for a in range(-4*m,6*m+1):
            for b in range(-4*m,6*m+1):
                # use half-integer powers through doubling q exponent: q=Q0^2? keep integer powers only
                e=4*m
                p=[2*q**e,s2*q**e,2*q**(e+a),2*q**(e+b)]
                bad=0
                for f in fr:
                    d=sg(det([p]+[X[v] for v in f]))
                    if d<=0: bad+=1
                best.append((bad,s2/2,a,b))
    best.sort(); print(best[:10])
