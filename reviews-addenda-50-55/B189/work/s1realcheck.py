# Reader A: direct check (no SAT) of the integer example printed by s1real.py
from s2scan import det
import itertools
E=['v','u','1','2','3','4','5']
P=dict(zip(E,[[352, 2131, -360, -3804], [2024, -647, 21, 1379], [1432, 885, -4571, 217], [1443, -1538, -2009, 1315], [-1562, -2464, -659, -3048], [-2696, -3134, 5304, -138], [-1300, -2132, 2398, 919]]))
C=dict(zip(E,[[1325, -1562, 1192, -3583], [1245, -1827, 792, 2291], [-2096, 662, -1179, 171], [1111, 2802, 1099, 805], [-2141, 1924, -1980, 2], [122, -93, 628, 723], [-3704, -5292, -250, -213]]))
sg=lambda x:(x>0)-(x<0)
chi=lambda S: sg(det([P[e]+[1] for e in S]))
phi=lambda S: sg(det([C[e] for e in S]))
def lam(S): return {s: (-1)**i*chi(S)*phi([t for t in S if t!=s]) for i,s in enumerate(S)}
def facet(T, pts): return len({chi(list(T)+[e]) for e in pts if e not in T})==1
L=['1','2','3','4','5']; ring=[('1','2'),('2','3'),('3','4'),('4','5'),('5','1')]
print('ring tetrahedra are facets of the 7 points:', all(facet(('v','u')+r, E) for r in ring))
print('ring tetrahedra signs (surface sign = lambda_e):', [lam(['v','u',i,j,[e for e in L if e not in (i,j)][0]])[[e for e in L if e not in (i,j)][0]] for i,j in ring])
def pat(w,T):
    l=lam([w]+list(T)); pos=[s for s in l if l[s]==1]; return len(pos)==5 or (len(pos)==1 and pos[0]!=w)
fv=[('u','1','2','3'),('u','1','3','4'),('u','1','4','5')]; fu=[('v','2','3','4'),('v','2','4','5'),('v','1','2','5')]
print('six patterns:', [pat('v',T) for T in fv]+[pat('u',T) for T in fu])
print('fans are hole tetrahedra (facet without w, w beyond):', all(facet(T,[e for e in E if e!='v']) and not facet(T,E) for T in fv), all(facet(T,[e for e in E if e!='u']) and not facet(T,E) for T in fu))
H=['1','2','3','4','5']
W_ok = all(facet(T,H) and chi(list(T)+['v'])!=chi(list(T)+[o]) and chi(list(T)+['u'])!=chi(list(T)+[o]) for T,o in [(('1','2','3','4'),'5'),(('1','2','4','5'),'3')])
print('1234, 1245 seen from v and u:', W_ok)
odd=lambda S: sum(1 for x in lam(S).values() if x==1)%2==1
print('product rules v1234 v1245 u1234 u1245 link:', odd(['v','1','2','3','4']), odd(['v','1','2','4','5']), odd(['u','1','2','3','4']), odd(['u','1','2','4','5']), odd(L))
print('all 6-sets split 3-3:', all(sum((-1)**i*chi([t for t in six if t!=s]) for i,s in enumerate(six))==0 for six in itertools.combinations(E,6)))
