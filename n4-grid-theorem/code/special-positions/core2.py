import pat,opt,sys,random,time
n=int(sys.argv[1]);tries=int(sys.argv[2]);random.seed(int(sys.argv[3]));steps=2500
f=lambda r,s:'*' if r==s else (r,s)
cells=[(i,j) for i in range(n) for j in range(n)]
order=[c for c in cells if c[0]!=c[1]];random.shuffle(order);t0=time.time()
for c in order:
    d=[x for x in cells if x!=c]
    r=pat.feas(pat.patt(n,f,d),tries,steps,pr=None,verbose=False)
    print(c,'NEEDED' if r[0] else 'removable','%.3g %.0fs'%(r[2],time.time()-t0),flush=True)
    if not r[0]: cells=d
print('CORE',len(cells));print('\n'.join(''.join('x' if (j,k) in cells else '.' for k in range(n)) for j in range(n)))
