# ring lemma: edge uv of degree 5, u and v normal, uv in one hole tetrahedron {p,q,u,v}: ring = x,p,q and the two fan neighbours a,b.
# If not, the ring holds a corner w outside {x,p,q,a,b}.  Named: x0 p1 q2 a3 u4 v5 b6, w7 (and 8 if both ring places are outside)
import subprocess
from om import model,same
from itertools import permutations
ok=tot=0
for extra in (1,2):
    n=7+extra
    for w in permutations(range(3,n),2):
        if 4 in w or 5 in w or any(z not in w for z in range(7,n)): continue
        C,lit=model(n)
        for i in range(3): t=(1,2,3+i,4+i); same(C,lit,t,[y for y in range(n) if y not in t],(0,))
        F={tuple(sorted(f)) for f in [(0,y,h,e) for y,z,ww in ((4,3,5),(5,4,6)) for h in (1,2) for e in (z,ww)]+[(4,5)+e for e in ((0,1),(0,2),(2,w[0]),(w[0],w[1]),(w[1],1))]}
        for t in F: same(C,lit,t,[y for y in range(n) if y not in t])
        nv=max(abs(l) for c in C for l in c); open('/tmp/d.cnf','w').write('p cnf %d %d\n'%(nv,len(C))+''.join(' '.join(map(str,c))+' 0\n' for c in C))
        a=subprocess.run(['cadical/build/cadical','/tmp/d.cnf','/tmp/d.drat'],capture_output=True,text=True).stdout; b=subprocess.run(['drat-trim/drat-trim','/tmp/d.cnf','/tmp/d.drat'],capture_output=True,text=True).stdout
        tot+=1; ok+='VERIFIED' in b; print(n,w,'s UNSATISFIABLE' in a,'VERIFIED' in b)
print(ok,'of',tot)
