import sys, random, collections, json
sys.path.insert(0,'/home/claude/review78/rev')
from mylib import det4, sg, Degen
from mycert import count, instance
n=4; N=int(sys.argv[1])
by=collections.defaultdict(collections.Counter)   # pattern -> Counter of (count02, count13, signset02, signset13)
for s in range(N):
    H,qs=instance(4,10**6+s)
    bits=[]
    for k in range(4):
        vk,vk1,q=H[k],H[(k+1)%4],qs[k]; a,b=H[(k+2)%4],H[(k+3)%4]
        bits.append(int(sg(det4(vk,q,vk1,a))!=sg(det4(vk,q,vk1,b))))
    try: r=count(H,qs)
    except Degen: continue
    d={}
    for tris,c,good in r:
        diag='02' if (0,1,2) in tris else '13'
        d[diag]=(c,tuple(sorted(good)))
    by[tuple(bits)][(d['02'][0],d['13'][0])]+=1
print('pattern(h_{k+2} crosses S_k, k=0..3) -> {(#certs diag02, #certs diag13): instances}')
for p in sorted(by): print(p, dict(by[p]))
print('patterns seen',len(by))
print('any instance with zero certificates for diagonal {0,2}?', any(c02==0 for p in by for (c02,c13) in by[p]))
print('pattern with no crossings (0,0,0,0):',dict(by.get((0,0,0,0),{})))
