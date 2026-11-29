#!/usr/bin/env python3
"""Controls 1: (a) the GP identity numerically; every GP clause holds on 40 random integer maps and fails on random signs;
(b) for the nine maps of maps.json and random maps: with chi fixed to the real chirotope the encoder reads back exactly the exact
degree (every view), every pair cost (every admissible view) and the exact cut number.   python3 -I ctl_basic.py maps.json"""
import sys, json, random, itertools
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import renc, exactA
from exactA import det4, degree, cuts_exact
rng=random.Random(7)
# (a)
for _ in range(200):
    p,q,a,b,c,d=[[rng.randint(-50,50) for _ in range(4)] for _ in range(6)]
    assert det4(p,q,a,b)*det4(p,q,c,d)-det4(p,q,a,c)*det4(p,q,b,d)+det4(p,q,a,d)*det4(p,q,b,c)==0
F=renc.Chiro(9); ncl=len(F.cl); print("GP clauses V=9:",ncl,"=",36*35*16)
for t in range(40):
    C=[[rng.randint(-999,999) for _ in range(4)] for _ in range(9)]
    asg=set(renc.real_assumptions(F,C))
    assert all(any(l in asg for l in cl) for cl in F.cl)
bad=0
for t in range(40):
    asg={v*rng.choice((1,-1)) for v in F.var.values()}
    bad+=not all(any(l in asg for l in cl) for cl in F.cl)
print("real chirotopes satisfy all GP clauses: 40/40; random sign patterns violating some clause:",bad,"/40")
# (b)
def readback(name,C):
    V=len(C); allv=list(range(V)); u=[3,-7,11,5]
    D=degree(C,u); cut,_=cuts_exact(C)
    a=[D-degree([C[x] for x in allv if x not in (j,(j+1)%V)],u) for j in range(V)]
    F=renc.Chiro(V,gp=False); As=renc.real_assumptions(F,C); ok=True
    # degree from every view: build ge counters, test by assumptions
    extra=[]
    for v in allv:
        p,m=F.terms(allv,v); ge=F.counter(p,m,D,D+1); extra+=[ge(D),-ge(D+1)] if ge(D+1) not in (None,0) else [ge(D)]
    for j in range(V):
        lab=[x for x in allv if x not in (j,(j+1)%V)]; Dj=D-a[j]
        for v in lab:
            p,m=F.terms(lab,v); ge=F.counter(p,m,Dj,Dj+1)
            for g,sgn_ in ((ge(Dj),1),(ge(Dj+1),-1)):
                if g is None: assert sgn_==1
                elif g==0: assert sgn_==-1
                else: extra.append(sgn_*g)
    r=renc.solve(F,assumptions=As+[e for e in extra if e])[0]; ok&=(r=="sat")
    # each single read-back literal must be forced: negating any one gives unsat (spot check 12 of them)
    for e in rng.sample([e for e in extra if e],12):
        ok&=(renc.solve(F,assumptions=As+[-e])[0]=="unsat")
    G=renc.Chiro(V,gp=False); G.cuts_at_most(cut); r1=renc.solve(G,assumptions=renc.real_assumptions(G,C))[0]
    H=renc.Chiro(V,gp=False); H.cuts_at_most(cut-2); r2=renc.solve(H,assumptions=renc.real_assumptions(H,C))[0]
    ok&=(r1=="sat" and r2=="unsat")
    print(("PASS " if ok else "FAIL ")+f"{name}: V={V} deg {D} from all {V} views, all pair costs {a} from all views, cuts {cut} (cap {cut}: {r1}, cap {cut-2}: {r2})",flush=True)
    return ok
M=json.load(open(sys.argv[1])); allok=True
for k,C in M.items(): allok&=readback(k,C)
for V in (7,8,9,10,11,12):
    for t in range(3):
        while True:
            C=[[rng.randint(-999,999) for _ in range(4)] for _ in range(V)]
            if exactA.all_minors_nonzero(C): break
        allok&=readback(f"random V={V} #{t}",C)
print("ALL CONTROLS PASS" if allok else "CONTROL FAILURE")
