import sys, random
sys.path.insert(0,'/home/claude/review78/rev')
from mylib import *
def tipdata(H,k,q):
    """returns sigma_k, psi_k, ncross (strict crossings, l not in k-1,k,k+1)"""
    n=len(H); vk,vk1=H[k],H[(k+1)%n]
    sig=psi=nc=0; Nminus=0
    for l in range(n):
        if l in ((k-1)%n,k,(k+1)%n): continue
        vl,vl1=H[l],H[(l+1)%n]
        eps=sg(det4(vk,vk1,vl,vl1))
        kap=ker5([vl,vl1,vk,vk1,q])
        if 0 in kap: raise Degen
        if sg(kap[0])!=sg(kap[1]): continue
        nc+=1
        s=sg(kap[0]); al,be,t=-s*sg(kap[2]),-s*sg(kap[3]),-s*sg(kap[4])
        inneg = (al<0 and be<0 and t<0)
        if inneg: sig+=eps
        if (eps==1 and t>0) or (eps==-1 and t<0): psi+=1
        # orientation sign iota = sgn D_k(v_{l+1}), D_k(y)=det(v_k,q,v_k+1,y)
        iota=sg(det4(vk,q,vk1,vl1))
        if iota==-1: Nminus+=1
    return sig,psi,nc,Nminus
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2])
    worst_up=-99; worst_low=99; viol_abs=0; tips=0; thmA_fail=0; psiN_fail=0; Q0=[]; nonneg_fail=0
    for it in range(N):
        n=rng.choice([6,7,8,9,10,12,14])
        H=[rvec(rng) for _ in range(n)]
        try:
            x=xH(H,rng)
            o=rvec(rng)
            sA=sum(tipdata(H,k,o)[0] for k in range(n))
            if sA!=x: thmA_fail+=1
            qs=[rvec(rng) for _ in range(n)]
            Spsi=0; half=0
            for k in range(n):
                s,p,nc,Nm=tipdata(H,k,qs[k]); tips+=1
                worst_up=max(worst_up,s-p); worst_low=min(worst_low,s+p)
                if abs(s)>p+1: viol_abs+=1
                if s+p<0: nonneg_fail+=1
                if p!=Nm: psiN_fail+=1
                Spsi+=p; half+=nc/2
            Q0.append((n,x,Spsi,half))
        except Degen:
            continue
    print('instances',len(Q0),'tips',tips,'ThmA failures',thmA_fail,'psi!=N- failures',psiN_fail)
    print('max(sigma-psi)=',worst_up,' min(sigma+psi)=',worst_low,' #|sigma|>psi+1:',viol_abs,' #phi<0:',nonneg_fail)
    print('max x - sum psi (random apexes):',max(a[1]-a[2] for a in Q0), ' max |x| - 1/2 sum#:',max(abs(a[1])-a[3] for a in Q0))
