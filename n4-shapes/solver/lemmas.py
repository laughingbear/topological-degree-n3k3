# Pattern-level checks (signs of 4-subsets free; no (R), no GP) of each step of the proof for U = {-2,0,1,3}, y=0, x=1, Z={3,-2}.
# Fans: the cold-reviewed encoder pat.Enc.fan (side +1: apex u-1, direction -C_{u+1}).  All signs below are of the untwisted map C.
import sys, itertools
import os; sys.path[:0]=[os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','n4-sparse-and-V14','solver')]  # own folder; pat.py of addendum 7
import pat
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
V=int(sys.argv[1]); m=lambda k:k%V
class E(pat.Enc):
    def piece(s, terms):
        lits=[];nm=0
        for c,u,N in terms:
            for _ in range(c):
                P,M=s.fan(m(u),tuple(sorted(m(k) for k in N)),1); lits+=P+[-q for q in M]; nm+=len(M)
        return lits,nm
    def ge(s, piece, K):     # clauses for  value(piece) >= K
        lits,nm=piece; bd=K+nm
        if bd<=0: return []
        if bd>len(lits): return [[]]
        c=CardEnc.atleast(lits=lits,bound=bd,top_id=s.n,encoding=EncType.totalizer); s.n=max(s.n,c.nv); return c.clauses
    def le(s, piece, K):     # value <= K
        lits,nm=piece; bd=K+nm
        if bd>=len(lits): return []
        if bd<0: return [[]]
        c=CardEnc.atmost(lits=lits,bound=bd,top_id=s.n,encoding=EncType.totalizer); s.n=max(s.n,c.nv); return c.clauses
y,x,z1,z2=0,1,3,-2; Z=[z1,z2]
Qy=[(1,y,N) for N in ([],[x],Z,[x]+Z)]
Qx=[(1,x,N) for N in ([],[y],Z,[y]+Z)]
B3=[(1,z1,[z2]),(1,z1,[y,x])]
Bm=[(1,z2,[]),(1,z2,[y,x,z1])]
def run(constraints, assum=()):
    """constraints: function(e) -> list of clauses; returns SAT?"""
    e=E(V); cl=constraints(e); s=Cadical153(bootstrap_with=e.cl+cl); r=s.solve(assumptions=list(assum)); s.delete(); return r
def D(e,*t): return e.lit(tuple(m(k) for k in t))      # literal: det(C_t0,...,C_t3) > 0
sig=lambda e,j: D(e,0,1,j,j+1)
def eq(a,b): return [[-a,b],[a,-b]]                    # a <-> b
def neq(a,b): return [[a,b],[-a,-b]]
res=[]
def chk(name, ok): res.append((name,ok)); print(f'V={V} {name}: {"OK" if ok else "FAIL"}', flush=True)
# L1-L3: piece bounds, by the value of e_z, and sharpness
for nm_,pc,(a,b_),bound0 in [('Qy',Qy,(2,3),2*V-11),('Qx',Qx,(-3,-2),2*V-11),('B3',B3,(2,3),V-5),('B-2',Bm,(-3,-2),V-5)]:
    for ez in (1,0):
        hi = bound0 - ez if nm_[0]=='Q' else bound0 - (1-ez)
        rel = (lambda e,a=a,b_=b_: eq(sig(e,a),sig(e,b_))) if ez else (lambda e,a=a,b_=b_: neq(sig(e,a),sig(e,b_)))
        over = run(lambda e: rel(e)+e.ge(e.piece(pc),hi+1))
        at = run(lambda e: rel(e)+e.ge(e.piece(pc),hi))
        chk(f'{nm_} <= {hi} when e={ez} (exceeding UNSAT, attained SAT)', (not over) and at)
# L4: B3 = V-5  ==>  sig2 = sig3 = +  and  det(2,3,1,4) = -det(2,3,0,4)
def notall(lits): return [[-l for l in lits]]
L4_viol = lambda e: e.ge(e.piece(B3),V-5)
r1 = run(lambda e: L4_viol(e)+[[-sig(e,2)]])          # sig2 = - possible?
r2 = run(lambda e: L4_viol(e)+[[-sig(e,3)]])
r3 = run(lambda e: L4_viol(e)+eq(D(e,2,3,1,4),D(e,2,3,0,4)))
chk('L4  B3=V-5 => sig2=+, sig3=+, det(2,3,1,4) = -det(2,3,0,4)', not (r1 or r2 or r3))
r1 = run(lambda e: e.ge(e.piece(Bm),V-5)+[[-sig(e,-3)]]); r2 = run(lambda e: e.ge(e.piece(Bm),V-5)+[[-sig(e,-2)]])
r3 = run(lambda e: e.ge(e.piece(Bm),V-5)+eq(D(e,-3,-2,1,-1),D(e,-3,-2,0,-1)))
chk("L4' B-2=V-5 => sig-3=+, sig-2=+, det(-3,-2,1,-1) = -det(-3,-2,0,-1)", not (r1 or r2 or r3))
# L5: Qx = 2V-12, sig-3=sig-2  ==>  sig2=sig3,  rho3*tau'4*sig3 = +,  sig4 = -tau'4      (rho3 = det(1,2,3,4), tau'4 = det(0,1,4,2))
base=lambda e: e.ge(e.piece(Qx),2*V-12)+eq(sig(e,-3),sig(e,-2))
r1=run(lambda e: base(e)+neq(sig(e,2),sig(e,3)))
# rho3*tau'4*sig3 = - : enumerate the 4 sign combos with product -
bad=False
for s1,s2,s3 in itertools.product((1,-1),repeat=3):
    if s1*s2*s3==-1: bad |= run(lambda e: base(e)+[[s1*D(e,1,2,3,4)],[s2*D(e,0,1,4,2)],[s3*sig(e,3)]])
r3=run(lambda e: base(e)+eq(sig(e,4),D(e,0,1,4,2)))
chk("L5  Qx=2V-12 & e-2 => sig2=sig3, det(1,2,3,4)*det(0,1,4,2)*sig3=+, sig4=-det(0,1,4,2)", not (r1 or bad or r3))
# L5': Qy = 2V-12, sig2=sig3  ==>  sig-3=sig-2?? (not claimed);  -p-3*tau-3*sig-3 = +,  sig-4 = tau-3,  sig alternates on 4..-4
base=lambda e: e.ge(e.piece(Qy),2*V-12)+eq(sig(e,2),sig(e,3))
bad=False
for s1,s2,s3 in itertools.product((1,-1),repeat=3):
    if -s1*s2*s3==-1: bad |= run(lambda e: base(e)+[[s1*D(e,-1,0,-3,-2)],[s2*D(e,-1,0,-3,1)],[s3*sig(e,-3)]])
r3=run(lambda e: base(e)+neq(sig(e,-4),D(e,-1,0,-3,1)))
alt=any(run(lambda e,j=j: base(e)+eq(sig(e,j),sig(e,j+1))) for j in range(4,V-4))
chk("L5' Qy=2V-12 & e3 => -det(-1,0,-3,-2)*det(-1,0,-3,1)*sig-3=+, sig-4=det(-1,0,-3,1), sig alternates on 4..-4", not (bad or r3 or alt))
# controls: both branches of L4 / L4' occur together with tightness (so the lemmas do not over-claim)
for br in (1,-1):
    chk(f'control: B3=V-5 with det(2,3,1,4)={br:+d} is SAT', run(lambda e: e.ge(e.piece(B3),V-5)+[[br*D(e,2,3,1,4)]]))
    chk(f'control: B-2=V-5 with det(-3,-2,1,-1)={br:+d} is SAT', run(lambda e: e.ge(e.piece(Bm),V-5)+[[br*D(e,-3,-2,1,-1)]]))
chk('control: Qx=2V-12 & e-2 with sig2=sig3 is SAT', run(lambda e: e.ge(e.piece(Qx),2*V-12)+eq(sig(e,-3),sig(e,-2))))
chk('control: Qy=2V-12 & e3 SAT', run(lambda e: e.ge(e.piece(Qy),2*V-12)+eq(sig(e,2),sig(e,3))))
print('ALL OK' if all(ok for _,ok in res) else 'SOME FAIL')
