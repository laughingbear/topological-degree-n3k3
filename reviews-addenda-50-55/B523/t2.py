# largest subsets by SAT with cardinality (exact), window inequality, property controls
import itertools, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def maxset(m,bad):
  idx={(j,k):1+(j-1)*m+k-1 for j in range(1,m+1) for k in range(1,m+1)}
  cl=[[-idx[c] for c in cells] for cells in bad(m)]
  def sat(t):
    ce=CardEnc.atleast(lits=list(idx.values()),bound=t,top_id=m*m,encoding=6 if False else 1)
    with Cadical153(bootstrap_with=cl+ce.clauses) as s:
      if not s.solve(): return None
      mo=set(x for x in s.get_model() if 0<x<=m*m)
      assert all(any(-l not in mo for l in c) for c in cl) and len(mo)>=t
      return len(mo)
  t=0
  while t<m*m:
    r=sat(t+1)
    if r is None: break
    t=r
  return t
def shape(F,ds):
  def bad(m):
    out=[]
    for d in ds(m):
      for j in range(1,m+1):
        for k in range(1,m+1):
          cells=[(j+d*x,k+d*y) for x,y in F]
          if all(1<=a<=m and 1<=b<=m for a,b in cells): out.append(cells)
    return out
  return bad
sq=[(0,0),(1,0),(0,1),(1,1)]; co=[(0,0),(1,0),(0,1)]; s3=[(x,y) for x in range(3) for y in range(3)]
pos=lambda m:range(1,m); non=lambda m:[d for d in range(-m,m) if d]
one=lambda m:[1]
lim={'square':7,'corner d>=1':8,'corner d!=0':8,'3x3 d>=1':8,'3x3 only d=1 (control)':8}
R={}
for name,b in [('square',shape(sq,pos)),('corner d>=1',shape(co,pos)),('corner d!=0',shape(co,non)),('3x3 d>=1',shape(s3,pos)),('3x3 only d=1 (control)',shape(s3,one))]:
  v=[]
  t0=time.time()
  for m in range(1,lim[name]+1):
    v.append(maxset(m,b))
    if time.time()-t0>18: break
  R[name]=v
  viol=[(m,M) for m in range(1,len(v)+1) for M in range(1,len(v)+1) if v[m-1]>(-(-m//M))**2*v[M-1]]
  print(name,v,"dens",[round(x/(i+1)**2,3) for i,x in enumerate(v)],"window ineq violations",viol,flush=True)
# toy graph properties X of families (isomorphism invariant, hereditary, points different)
def tri(m):  # no three members pairwise sharing a point in three different points
  out=[]
  C=[(j,k) for j in range(1,m+1) for k in range(1,m+1)]
  P=lambda c:{('a',c[0]-c[1]),('b',c[0]),('c',c[1])}
  for x,y,z in itertools.combinations(C,3):
    p,q,r=P(x)&P(y),P(y)&P(z),P(x)&P(z)
    if p and q and r and len(p|q|r)==3: out.append([x,y,z])
  return out
def disj(m): # no 4 pairwise disjoint members
  C=[(j,k) for j in range(1,m+1) for k in range(1,m+1)]
  P=lambda c:{('a',c[0]-c[1]),('b',c[0]),('c',c[1])}
  return [list(q) for q in itertools.combinations(C,4) if all(not P(x)&P(y) for x,y in itertools.combinations(q,2))]
def name(m): # control: depends on names: only hubs >=0 allowed
  return [[(j,k)] for j in range(1,m+1) for k in range(1,m+1) if j<k]
for nm,b,L in [('no triangle of 3',tri,7),('no 4 disjoint',disj,6),('CONTROL names matter (hub>=0)',name,8)]:
  v=[]; t0=time.time()
  for m in range(1,L+1):
    v.append(maxset(m,b))
    if time.time()-t0>20: break
  viol=[(m,M) for m in range(1,len(v)+1) for M in range(1,len(v)+1) if v[m-1]>(-(-m//M))**2*v[M-1]]
  print(nm,v,[round(x/(i+1)**2,3) for i,x in enumerate(v)],"violations",viol,flush=True)
