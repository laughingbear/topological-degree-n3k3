"""independent check of dp without patterns, WITH not-clean triangles and damage 3: value iteration over glued-triangle descriptions.
python3 bell.py weights.json -> minimal weight of a closed tree with >= 2 tetrahedra (minus c0)"""
import sys,json,itertools as I
from fractions import Fraction as Fr
from math import lcm
import numpy as np
TAB=np.fromfile('table.bin',np.uint8).reshape(81,16384)
w={a:Fr(b) for a,b in json.load(open(sys.argv[1])).items()};s=1
for a in w: s=lcm(s,w[a].denominator)
w={a:int(b*s) for a,b in w.items()};U=s;INF=10**12
FACE=[(0,1,2),(2,3,0),(1,2,3),(3,0,1)]
LAB=[('R',1),('P',1),('P',-1),('Q',1),('Q',-1)]
val={}
def canon(t): return min(t,t[1:]+t[:1],t[2:]+t[:2])
def desc(f,side,pq,pd=None):
    """glued face f of a tetrahedron: circular list of its three sides, each (label as D-q, D-p or third label, sign seen from the third corner)"""
    return canon(tuple(side))+(pq,)
nodes=[]
for L in I.product(LAB,repeat=4):
    for ac in (1,-1):
        for bd in (1,-1): nodes.append((L,ac,bd))
def faces(L,ac,bd):
    """per face: clean options (weight,hidden,pq), glue options (key without pq)"""
    out=[]
    sd={(0,1):L[0],(1,2):L[1],(2,3):L[2],(3,0):L[3]}
    dg={(0,2):('Q',{1:ac,3:-ac}),(1,3):('P',{0:bd,2:-bd})}
    for f,(x,y,z) in enumerate(FACE):
        mine='Q' if f<2 else 'P';oth='P' if f<2 else 'Q'
        d=dg[tuple(sorted((x,z)))][1][y];A,B=sd[(x,y)],sd[(y,z)]
        cl=[]
        if A[0]!=oth and B[0]!=oth:
            inn=1+(A[0]!='R')+(B[0]!='R');pos=(A[1]>0)+(B[1]>0)+(d>0)
            if pos==3: cl=[(w[{1:'m',2:'a1',3:'bs'}[inn]],1,3),(w[{1:'u',2:'a2',3:'bi'}[inn]],0,3)]
            elif pos==0 and inn==3: pq=2 if mine=='Q' else 1;cl=[(w['Xb'],1,pq),(w['h'],0,pq)]
            elif pos==1:
                neg=[v for v in (A,B) if v[1]<0]
                if all(v[0]!='R' for v in neg): cl=[(w['b2'] if inn==3 else w['M'],0,0)]
        gl=[]
        me=('D'+mine,d)
        if A[0]==oth: gl.append((('D'+oth,A[1]),B,me))
        if B[0]==oth: gl.append((A,('D'+oth,B[1]),me))
        out.append((cl,[canon(g) for g in gl],mine))
    return out
FN=[(L,ac,bd,faces(L,ac,bd)) for L,ac,bd in nodes]
def sweep():
    ch=False;best=INF
    for L,ac,bd,F in FN:
        base=sum((v>0)<<i for i,v in enumerate([L[0][1],L[1][1],L[2][1],L[3][1],ac,bd]))
        # options per face: (weight, status, pq, glue key or None)
        O=[]
        for f,(cl,gl,mine) in enumerate(F):
            o=[(a,1+h,pq,None) for a,h,pq in cl]
            for g in gl:
                for pq in range(4): o.append((val.get((g,pq,mine),INF),0,pq,(g,pq)))
            O.append(o)
        # free: damage 3 or one not-clean
        fr=[min([(w['OM'],None)]+[(a[0],a[3]) for a in o],key=lambda t:t[0]) for o in O]
        def upd(f,pqk,v):
            nonlocal ch
            g,pq=pqk;k=(g,pq,'P' if F[f][2]=='Q' else 'Q')  # seen by the neighbour: value of the part hanging at its face of the other kind
            if v<val.get(k,INF): val[k]=v;ch=True
        for up in (None,0,1,2,3):
            r=[f for f in range(4) if f!=up];t=sum(fr[f][0] for f in r);t+=min([3*U]+[w['OM']-fr[f][0] for f in r])
            if up is None:
                for fg in range(4):          # one face forced to be glued
                    gg=min([val.get((g,pq,F[fg][2]),INF) for g in F[fg][1] for pq in range(4)],default=INF);r3=[f for f in range(4) if f!=fg]
                    best=min(best,gg+sum(fr[f][0] for f in r3)+min([3*U]+[w['OM']-fr[f][0] for f in r3]))
            else:
                for g in F[up][1]:
                    for pq in range(4): upd(up,(g,pq),t)
        # clean nodes
        for a in O[0]:
            for b in O[1]:
                if a[0]+b[0]>=2*INF: continue
                for c in O[2]:
                    for d in O[3]:
                        o=(a,b,c,d);nI=sum(x[0]>=INF for x in o)
                        if nI>1: continue
                        if not any(x[3] for x in o): continue
                        st=sum(x[1]*3**f for f,x in enumerate(o));bt=base|sum((x[2]&1)<<(6+f)|(x[2]>>1)<<(10+f) for f,x in enumerate(o))
                        if TAB[st,bt]>=3: continue
                        T=sum(x[0] for x in o)
                        if nI==0: best=min(best,T)
                        for f in range(4):
                            if o[f][3] and (nI==0 or o[f][0]>=INF): upd(f,o[f][3],T-o[f][0])
    return ch,best
while True:
    ch,b=sweep();print(b,flush=True)
    if not ch: break
print('fixed point: minimal closed total',(b-w['c0']),'scale',s)
