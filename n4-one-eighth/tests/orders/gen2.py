import random,sys
exec(open('gen.py').read().split("for k in (2,3,4):")[0])
def twisted(k,rng): # hub-independent: even digits, random pattern in every block
    def f(k):
        if k==0: return [(0,0)]
        h=2**(k-1);p=rng.sample(range(4),4);r=[]
        for q in p: r+=[(h*(q//2)+a,h*(q%2)+b) for a,b in f(k-1)]
        return r
    return f(k)
def thin(o,p,rng): return [c for c in o if rng.random()<p]
for sd in range(3):
    for n in (32,64):
        r=random.Random(100+sd)
        out('halves_change_s%d'%sd,n,var(list(range(n)),list(range(n)),r,False))
        out('halves_change_round_s%d'%sd,n,var(list(range(n)),list(range(n)),r,True))
        out('random_patterns_s%d'%sd,n,twisted(n.bit_length()-1,r))
    out('half_of_the_members_s%d'%sd,64,thin(var(list(range(64)),list(range(64)),r,False),.5,r))
    o=rowlex(64);r.shuffle(o);out('random_order_s%d'%sd,64,o)
