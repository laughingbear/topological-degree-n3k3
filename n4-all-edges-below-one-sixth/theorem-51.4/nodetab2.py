# as nodetab.py, but also the signs of the glued triangles: A = s(p,x,y,z), B = -s(q,x,y,z), x,y,z in the circular order (so that turning over changes nothing and exchanging the ends exchanges A and B).
# lists for each type all allowed (A,B) of its glued faces. usage nodetab2.py part parts
import sys
from nodetab import *
def allowed(c):
    e,ac,bd,fs=c; M=model(*c); L=M.L; got=[]
    lits=[]
    for f in range(4):
        if fs[f]==0:
            t=tuple(sorted(x+2 for x in FC[f])); lits+= [L.s(0,*t),-L.s(1,*t)]
    def on(val):
        v=[val(l) for l in lits]; got.append(tuple(int(x) for x in v)); return [-l if x else l for l,x in zip(lits,v)]
    r=M.run(600,on); assert r=='IMPOSSIBLE',r
    return sorted(got),M
if __name__=='__main__':
    i0,n=int(sys.argv[1]),int(sys.argv[2])
    for i,c in enumerate(cases()):
        if i%n!=i0: continue
        g,_=allowed(c); print(key(*c),sum(1 for x in c[3] if x==0),len(g),' '.join(''.join(map(str,x)) for x in g))
