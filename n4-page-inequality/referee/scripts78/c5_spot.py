import sys, random, json, collections
sys.path[:0]=['/home/claude/review78/rev','/home/claude/review78']
from memb import *          # their environment (for ear.State)
import ear
import mycert
from mylib import cross4
rng=random.Random(2024)
stats=collections.Counter(); per=[]
def same_dir(u,v):
    # u = c v with c>0 ?
    import fractions
    r=None
    for a,b in zip(u,v):
        if (a==0)!=(b==0): return False
        if a==0: continue
        f=fractions.Fraction(a,b)
        if r is None: r=f
        elif f!=r: return False
    return r>0
def _main():
  pass
for it in (range(int(sys.argv[1])) if __name__=="__main__" else []):
    n=rng.choice([6,6,7,7])
    H,qs=mycert.instance(n,5000+it)
    st=ear.State(H,qs); mv=st.moves()
    valid={(m[1],m[2]):m for m in mv}
    stats['instances']+=1; stats['first_moves_total']+=2*n; stats['first_moves_valid']+=len(valid)
    res=mycert.count(H,qs)
    Nm=[cross4(H[k],qs[k],H[(k+1)%n]) for k in range(n)]
    has_safe_a0=False; any_safe=False
    for (k,s),m in valid.items():
        tri=tuple(sorted(((k-1)%n,k,(k+1)%n))); t=m[3]
        safe=False
        for tris,c,good in res:
            if tri not in tris: continue
            idx=tris.index(tri); g=cross4(*[Nm[x] for x in tri])
            for sv in good:
                p=tuple(sv[idx]*x for x in g)
                if same_dir(p,t): safe=True; break
            if safe: break
        a=st.metrics(m)[0]
        stats['safe']+=safe; stats['a0']+= (a==0); stats['a0_unsafe']+= (a==0 and not safe)
        if safe and a==0: has_safe_a0=True
        any_safe|=safe
    stats['inst_with_safe_a0']+=has_safe_a0; stats['inst_with_cert']+=any_safe
    # G0 random completion vs certificate existence
    ok,rem=ear.run_rule(H,qs,'G0',rng); stats['G0_success']+=ok
    if not ok: stats['G0_dead_at_%d'%rem]+=1
    stats['inst_cert_exists']+= sum(c for _,c,_ in res)>0
if __name__=="__main__": print(dict(stats))
