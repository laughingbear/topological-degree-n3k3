from real import *
for f in sorted(glob.glob(B+'h12-prover/out/s33_*.txt')):
    P,Q,H=load(f);o=[int(z) for z in f[-9:-6]];H=[H[i] for i in o]
    T=Track(3,3);am=allm(P,Q,H);s=signs(T,P,Q,H);full=[(k,k+x,x) for k in range(3) for x in range(3)]
    print(f[-13:],'track members',sum(m in am for m in full),'zero dets',sum(s[c]==0 for c in T.var),'wrong constants',sum(s[c]!=v for c,v in T.val.items()),end=' ')
    sig={v:s[c] for c,v in T.var.items()}
    print('broken',len(T.broken(sig)) if all(sig.values()) else 'n/a','t',['%.3g'%float(h[0]) for h in H])
