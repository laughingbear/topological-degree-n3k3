import sys, random
sys.path.insert(0,'/home/claude/review78/rev')
from mylib import *
from c1_tests import tipdata
rng=random.Random(5); agree=agree2=tot=0
for it in range(200):
    n=rng.choice([6,7,8,9,10]); H=[rvec(rng) for _ in range(n)]; Q=[rvec(rng) for _ in range(n)]
    for k in range(n):
        try: s,p,nc,_=tipdata(H,k,Q[k])
        except Degen: continue
        vk,vk1,q=H[k],H[(k+1)%n],Q[k]; c1=c2=0
        for l in range(n):
            if l in ((k-1)%n,k,(k+1)%n): continue
            a,b=H[l],H[(l+1)%n]
            da,db=det4(vk,q,vk1,a),det4(vk,q,vk1,b)
            if sg(da)==sg(db): continue
            kap=ker5([a,b,vk,vk1,q]); s0=sg(kap[0])
            inside=all(-s0*sg(kap[i])<0 for i in (2,3,4)); iota=sg(db)
            c1+= (iota==-1 and not inside) or (iota==1 and inside)
            c2+= (iota==1 and not inside) or (iota==-1 and inside)
        tot+=1; agree+=(c1==s+p); agree2+=(c2==s+p)
print('tips',tot,'Fable-rule cost == phi_k:',agree,' swapped-rule cost == phi_k:',agree2)
