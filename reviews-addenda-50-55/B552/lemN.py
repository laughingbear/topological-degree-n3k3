# Lemma N with everything unknown, both cases; hubs demanded only as listed; pairs = those used
import circ, circ2
from z3 import *
def go(name,order,mem,pairs):
    s,C,T,D=circ.build(order,mem,pairs,None,forbid=False)
    # normal form fixes scaling; t_e=0
    r=circ2.run(s+[T['e']==0,Real('c')>0,Real('c')<1],100,'nra'); print(name,r[0],r[1],flush=True); return r
B={'e':('p','q'),'A':('P','q'),'B':('p','Q')}
def pairs(o,full):
    m=[(x,y) for i,x in enumerate(o) for y in o[i+1:]]
    if full: return m
    return [(x,y) for x,y in m if x in B or y in B]
for g1,h1 in (('g','h'),('h','g')):
  for x,y in (('A','B'),('B','A')):
    # N, times: gm,hm before e; g,h in gap after e; gp,hp after the last
    mem=dict(B,gm=('P',),hm=('Q',),g=('P',),h=('Q',),gp=('P',),hp=('Q',))
    o=['gm','hm','e',g1,h1,x,y,'gp','hp']; go('N e<A,B  '+' '.join(o),o,mem,pairs(o,False))
    o=['gm','hm',x,y,g1,h1,'e','gp','hp']; go('N A,B<e  '+' '.join(o),o,mem,pairs(o,False))
# controls
o=['gm','hm','e','A','B','gp','hp']; mem=dict(B,gm=('P',),hm=('Q',),gp=('P',),hp=('Q',)); go('control: no hubs in the gap after e',o,mem,pairs(o,True))
o=['gm','hm','e','g','A','B','gp','hp']; mem=dict(B,g=('P',),gm=('P',),hm=('Q',),gp=('P',),hp=('Q',)); go('control: only p\' has a hub there',o,mem,pairs(o,True))
o=['gm','hm','e','h','A','B','gp','hp']; mem=dict(B,h=('Q',),gm=('P',),hm=('Q',),gp=('P',),hp=('Q',)); go('control: only q\' has a hub there',o,mem,pairs(o,True))
o=['e','g','h','A','B']; mem=dict(B,g=('P',),h=('Q',)); go('control: no hubs before e and after A,B',o,mem,pairs(o,True))
o=['gm','hm','A','e','B','gp','hp']; mem=dict(B,gm=('P',),hm=('Q',),gp=('P',),hp=('Q',)); go('control: A<e<B',o,mem,pairs(o,True))
