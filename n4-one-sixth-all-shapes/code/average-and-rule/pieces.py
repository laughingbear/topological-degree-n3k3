"""Exact small pieces (corners are named, none may coincide), plus nz further corners in general position."""
import sys,time; sys.path.insert(0,"/home/claude/round-15")
from patch import *
class Piece(Patch):
    def __init__(s,n,nz,edges=True):
        super().__init__(n,nz); s.ufacets()
        if edges: s.all_edges()
        s.TRUE=s.new(); s.cl.append([s.TRUE])
    def K(s,*t): # surface tetrahedron, positive
        t=tuple(sorted(t)); s.facet(s.TRUE,t)
        for z in range(s.n,s.N): s.parrule([],z,t,1)
    def notK(s,*t): s.cl.append([-s.F[tuple(sorted(t))]])   # only used for tetrahedra known not to be on the surface AND seen in the piece
    def node(s,v,T,ty,x=None): # ty 5: all five faces positive; ty 1: only the face opposite x positive
        T=tuple(sorted(T)); s.hole(s.TRUE,v,T); S=tuple(sorted(T+(v,)))
        for i in S: s.cl.append([s.lam(S,i) if (ty==5 or i==x) else -s.lam(S,i)])
        for z in range(s.n,s.N): s.parrule([],z,T,-1 if ty==5 else 1)
        for a,b in comb(T,2):
            tri=(v,a,b); s.cl.append([s.F[tuple(sorted(tri+(e,)))] for e in range(s.N) if e not in tri])
def star(nz,kinds):
    # corner v=0; branching hole tetrahedron {1;2,3,4}: tetrahedron 0234 on the surface; neighbours across 1ab with new corners 5,6,7
    p=Piece(5+len(kinds),nz); p.K(0,2,3,4); p.node(0,(1,2,3,4),1,x=1)
    for k,(a,b),y in zip(kinds,((2,3),(3,4),(2,4)),(5,6,7)):
        p.node(0,(1,a,b,y),5)
        faces=[(a,b),(1,a),(1,b)]
        if k=='L':
            for f in faces: p.K(0,y,*f)
        elif k in 'abc': # path: the face number 'abc'.index(k) is the inner one, the other two on the surface
            for i,f in enumerate(faces):
                if i!='abc'.index(k): p.K(0,y,*f)
    return p
if __name__=='__main__':
    lim=float(sys.argv[1]); 
    for a in sys.argv[2:]:
        kinds,nz=a.split('+'); p=star(int(nz),'' if kinds=='-' else kinds)
        r,m,t=p.solve(); print('branching tetrahedron with neighbours',kinds,'extra corners',nz,'SAT' if r else 'UNSAT',round(t,1),'s',flush=True)
