# random lists of patterns + random weights: (a) brute force (pairs of fans) = star count, star by star, k<=K; (b) least F of the fixed point against the least F of the brute-force stars
import random,sys,subprocess,sat,attack,os
random.seed(int(sys.argv[1]));K=int(sys.argv[2]);R=int(sys.argv[3]);m=int(sys.argv[4]);PS=sat.read('patterns.pat');tag='r%s_%d'%(sys.argv[1],K)
same=eq=lowk=div=0
for tr in range(R):
    L=[]
    for P in random.sample(PS,m):
        L.append(sat.Pattern(P.idx,P.n,P.tets,random.sample(P.objs,random.randint(1,len(P.objs)))))
    fn=tag+'.pat'
    if os.path.exists(fn): os.remove(fn)
    for i,P in enumerate(L): attack.write(P,i,fn)
    a=subprocess.run(['python3','brute.py',str(K),fn,'table'],capture_output=True,text=True).stdout;b=subprocess.run(['./starfix','count',fn,str(K)],capture_output=True,text=True).stdout
    assert a==b,(tr,);same+=1
    fe=[tuple(map(int,l.split()[2:12])) for l in a.splitlines()]
    for _ in range(20):
        w=[0]+[random.randint(-30,100) for _ in range(10)];wf=tag+'.w';open(wf,'w').write(' '.join(map(str,w)))
        o=subprocess.run(['./starfix','fix',fn,wf,'eps','-100000','stopbelow','-100000','rounds','40'],capture_output=True,text=True,env={'OMP_NUM_THREADS':'1'}).stdout
        F=[l for l in o.splitlines() if l.startswith('FIXED')]
        if not F or not fe: div+=1;continue
        x=int(F[0].split()[5]);y=min(sum(p*q for p,q in zip(w[1:],f)) for f in fe)
        assert x<=y,(x,y); eq+=x==y;lowk+=x<y
print('lists',same,'all equal star by star up to k =',K,'; weights: fixed point least = brute least',eq,', least at larger k',lowk,', no fixed point (unbounded)',div)
