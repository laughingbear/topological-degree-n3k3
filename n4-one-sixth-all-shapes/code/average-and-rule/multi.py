"""Several independent small pieces of one large shape near 1/6. Corners of different pieces are different, and for almost every
choice each corner of one piece is a general corner for the other pieces: the parity rule holds and all edges between them exist.
Piece kinds (corner names local):
 T : one surface tetrahedron 0123
 L : edge 01 in exactly three tetrahedra, neighbours 2,3,4; hole tetrahedra at 0 and at 1, all five faces positive      (5 corners)
 B : corner 0, branching hole tetrahedron {1;2,3,4}, 0234 on the surface                                                (5 corners)
 C : B with one leaf neighbour across 123 with new corner 5                                                             (6 corners)
 D : B with two leaf neighbours (across 123 and 134, new corners 5, 6)                                                   (7 corners)
 E : D with a third neighbour across 124, new corner 7, path type (inner face 2,4,7)                                     (8 corners)
"""
import sys,time; sys.path.insert(0,"/home/claude/round-15")
from patch import *
SIZE=dict(T=4,L=5,B=5,C=6,D=7,E=8,Z=1)
def pieces(k,o):
    K=[];N=[] # surface tetrahedra; hole tetrahedra (v,T,type,x)
    q=lambda *a: tuple(o+i for i in a)
    if k=='T': K=[q(0,1,2,3)]
    if k=='L': K=[q(0,1,2,3),q(0,1,3,4),q(0,1,2,4)]; N=[(o,q(1,2,3,4),5,None),(o+1,q(0,2,3,4),5,None)]
    if k in 'BCDE':
        K=[q(0,2,3,4)]; N=[(o,q(1,2,3,4),1,o+1)]
        for (a,b,y),ok in(((2,3,5),k in 'CDE'),((3,4,6),k in 'DE')):
            if ok: # leaf at 0 with top y: edge 0y in exactly three tetrahedra
                K+=[q(0,y,a,b),q(0,y,1,a),q(0,y,1,b)]; N+=[(o,q(y,1,a,b),5,None),(o+y,q(0,1,a,b),5,None)]
        if k=='E': K+=[q(0,7,1,2),q(0,7,1,4)]; N+=[(o,q(7,1,2,4),5,None)]
    return K,N
class Multi(Patch):
    def __init__(s,kinds,parity=True,edges=True):
        n=sum(SIZE[k] for k in kinds); super().__init__(n,0); s.ufacets()
        if edges: s.all_edges()
        o=0; s.info=[]
        for k in kinds:
            K,N=pieces(k,o); own=set(range(o,o+SIZE[k])); oth=[z for z in range(n) if z not in own]; o+=SIZE[k]
            for t in K:
                t=tuple(sorted(t))
                for e in range(n):
                    if e not in t: s.eq([],s.side(t,e),s.C[t])
                if parity:
                    for z in oth: s.parrule([],z,t,1)
            for v,T,ty,x in N:
                T=tuple(sorted(T)); S=tuple(sorted(T+(v,)))
                for e in range(n):
                    if e not in S: s.eq([],s.side(T,e),-s.side(T,v))
                for i in S: s.cl.append([s.lam(S,i) if (ty==5 or i==x) else -s.lam(S,i)])
                if parity:
                    for z in oth: s.parrule([],z,T,-1 if ty==5 else 1)
                for a,b in comb(T,2):
                    tri=(v,a,b); s.cl.append([s.F[tuple(sorted(tri+(e,)))] for e in range(n) if e not in tri])
if __name__=='__main__':
    for a in sys.argv[1:]:
        p=Multi(a); r,m,t=p.solve(); print(a,p.n,'corners','SAT' if r else 'UNSAT',round(t,1),'s',flush=True)
