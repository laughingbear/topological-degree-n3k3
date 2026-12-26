from circ import circle
import itertools
def lrays(S,q,rng):
    pass
def mem(m,corner=False):
    return [(j,k) for j in range(1,m+1) for k in range(1,m+1) if (j-k)%2==0 and (corner or not(m%2==1 and (j,k)==(m,1)))]
class Tester:
    def __init__(s,m,M,check=False): s.m=m;s.M=M;s.q=4*(M+m);s.cache={};s.check=check
    def key(s,t):
        j0=min(x[0] for x in t);k0=min(x[1] for x in t)
        return 2*s.M+j0+k0, tuple(sorted((a-j0,b-k0) for a,b in t))
    def bad(s,t):
        K=s.key(t)
        r=s.cache.get(K)
        if r is None:
            S,p=K;q=s.q;ray={};T=[]
            for a,b in p:
                i=a-b
                ray['A',i]=(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1)
                ray['B',a]=(q,-a*q,0,q**(2*a))
                ray['C',b]=(1,S+b,q**(2*b),0)
                T.append((('A',i),('B',a),('C',b)))
            r=s.cache[K]=circle(T,ray,s.check)
        return r
def raw(m,M,t):
    from p822 import rays
    R=rays(m,M); q=4*(M+m)
    for i in (-(m-1),m-1): R['A',i]=(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1)
    return circle([(('A',a-b),('B',a),('C',b)) for a,b in t],R,True)
if __name__=='__main__':
    import time
    for m,M in((4,1),(5,1),(6,1)):
        t0=time.time();X=Tester(m,M,True);Z=mem(m)
        r=[X.bad(t) for t in itertools.combinations(Z,3)]
        r2=[raw(m,M,t) for t in itertools.combinations(Z,3)]
        print(m,len(Z),sum(r),len(r),100*sum(r)/len(r),r==r2,len(X.cache),time.time()-t0)
