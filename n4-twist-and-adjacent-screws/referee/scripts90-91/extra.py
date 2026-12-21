import sys; sys.path.insert(0,'/home/claude/review90/rev')
import lkw
from lkw import screw, safe
from crit import crit
import itertools
# Theorem S on a wider set: all V=5..41 (odd too), all |a|,|b|<V/2, a<b? (a,b) any signs; check x and (V even) x2, sigma
viol=0; n={'x':0,'x2':0,'sig':0}
for V in range(5,42):
    for a in range(-(V-1)//2,(V+1)//2):
        for b in range(-(V-1)//2,(V+1)//2):
            if abs(a)>=abs(b) or a==0: continue
            P=screw(V,a,b)
            if crit(V,a,b,'x')==(True,True):
                n['x']+=1; v=safe(lkw.x,P)
                if v!=a*b: viol+=1; print('X VIOL',V,a,b,v)
            if V%2==0 and crit(V,a,b,'x2')==(True,True):
                n['x2']+=1; v=safe(lkw.x2,P)
                if v!=2*a*b: viol+=1; print('X2 VIOL',V,a,b,v)
            if V%2==0 and crit(V,a,b,'sig')==(True,True):
                n['sig']+=1; v=safe(lkw.sigma,P)
                if v!=2*a*b: viol+=1; print('SIG VIOL',V,a,b,v)
print('Theorem S tested on',n,'violations',viol)
# closed (authors-style) vs open
