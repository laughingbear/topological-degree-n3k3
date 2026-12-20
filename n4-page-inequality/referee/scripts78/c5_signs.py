import sys, random
sys.path[:0]=['/home/claude/review78/rev','/home/claude/review78']
from memb import *
import ear, trees, mycert
from mylib import cross4
from c5_spot import same_dir
mism=0; tot=0
for it in range(25):
    n=[6,7][it%2]; H,qs=mycert.instance(n,7000+it)
    st=ear.State(H,qs); valid={(m[1],m[2]):m for m in st.moves()}
    res=mycert.count(H,qs); Nm=[cross4(H[k],qs[k],H[(k+1)%n]) for k in range(n)]
    allT=trees.triangulations(n)
    for (k,s),m in valid.items():
        tri=tuple(sorted(((k-1)%n,k,(k+1)%n)))
        Ts=[T for T in allT if tri in [tuple(sorted(t)) for t in T]]
        o=trees.certificates(H,qs,limit=1,mode='short',only_T=Ts,fix={tri:s}); theirs=o['tri_with_cert']>0
        mine=False
        for tris,c,good in res:
            if tri not in tris: continue
            i=tris.index(tri); g=cross4(*[Nm[x] for x in tri])
            if any(same_dir(tuple(sv[i]*x for x in g),m[3]) for sv in good): mine=True; break
        tot+=1; mism+=(mine!=theirs)
print('moves',tot,'safe1-vs-reviewer mismatches',mism)
