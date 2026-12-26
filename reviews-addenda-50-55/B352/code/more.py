from real import *
print('hub permutations giving full tracks')
for f in sorted(glob.glob(B+'h12-prover/out/s33_*.txt')):
    P,Q,H=load(f)
    for pp in itertools.permutations(range(3)):
        for rp in ((0,1,2),(2,1,0)):
            HH=[H[i] for i in pp];PP=[P[i] for i in rp]
            n=sum(member(PP,Q,HH,(k,k+x,x)) is not None for k in range(3) for x in range(3))
            if n>=8: print(f[-13:],'hubs',pp,'p',rp,n,'t',['%.3g'%float(h[0]) for h in H])
# (S) clauses on real sign vectors
for f in [B+'h10-build/p3/m43_1.txt',B+'h10-build/p3/m43_5.txt']:
    P,Q,H=load(f);T=Track(4,3);s=signs(T,P,Q,H);sig={v:s[c] for c,v in T.var.items()}
    print('S clauses broken by',f[-9:],sum(all(sig[abs(l)]!=sgn(l) for l in c) for c in T.Sclauses()))
rnd=random.Random(77);T=Track(4,3);tot=0;bad=0;n=0;t0=time.time()
while time.time()-t0<100:
    P=[[Fr(rnd.randint(1,999),rnd.choice((9,99,999))),Fr(rnd.randint(1,999),rnd.choice((9,99,999))),Fr(rnd.randint(-999,999),99)] for _ in range(4)]
    Q=[[Fr(rnd.randint(1,999),rnd.choice((9,99,999))),-Fr(rnd.randint(1,999),rnd.choice((9,99,999))),Fr(rnd.randint(-999,999),99)] for _ in range(6)]
    H=[[Fr(rnd.randint(1,999),rnd.choice((9,99,999))),Fr(rnd.randint(-999,999),99)] for _ in range(3)]
    am=allm(P,Q,H)
    if len(am)<6: continue
    s=signs(T,P,Q,H)
    if not all(s[c] for c in T.var): continue
    n+=1;tot+=len(am);sig={v:s[c] for c,v in T.var.items()}
    bad+=len(T.broken(sig,[(k,4+j,10+x) for k,j,x in am]))
print('random configurations',n,'members',tot,'broken rules',bad)
