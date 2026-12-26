import sys; sys.argv=['x','0']
exec(open('lemC.py').read().split('tot={}')[0])
rng=random.Random(1); g=rng.choice([4,4,5,6,7,8,10,12,15,20]); H=rng.choice([2,5,50,1000])
P,G=rnd(rng,g,H); C=Close(P,G,rng)
print(g,len(G),C.g,C.new1,C.N1,C.axn,len({frozenset((t[i],t[i-1])) for t in G for i in range(3)}))
for s in range(1,60):
    rng=random.Random(s); g=rng.choice([4,4,5,6,7,8,10,12,15,20]); H=rng.choice([2,5,50,1000])
    P,G=rnd(rng,g,H); C=Close(P,G,rng); 
    if C.new1>12*g-16 or C.N1>10*g-12: print(s,g,len(G),C.g,C.new1,C.N1,len(C.P)-len(P)); break
