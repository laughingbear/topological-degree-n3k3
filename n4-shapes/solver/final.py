import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# The theorem at pattern level with ONLY the Theorem-Q four-ordering sum (side +1 fans):
#  (a) 4S >= 16b-20 is SAT without Radon (control; = pattern maximum) ;  (b) UNSAT with Radon on W1={0..4}, W2={-3..1} ;
#  (c) without Radon, every solution with 4S >= 16b-20 has W1 or W2 totally cyclic ; (d) each window alone is not enough.
import sys, itertools, os
sys.argv=[sys.argv[0]]+sys.argv[1:2]
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'lemmas.py')).read().split("res=[]")[0])
b=(V-3)//2; K=16*b-20
ALL4=Qy+Qx+[(2,u,N) for _,u,N in B3]+[(2,u,N) for _,u,N in Bm]
def circ(e,Q):
    Q=tuple(sorted(m(q) for q in Q)); return [(-1)**i*e.var[tuple(q for q in Q if q!=Q[i])] for i in range(5)]
def radon(e,Q): c=circ(e,Q); return [c,[-l for l in c]]
W1=range(0,5); W2=range(-3,2)
a=run(lambda e: e.ge(e.piece(ALL4),K)); a2=run(lambda e: e.ge(e.piece(ALL4),K+1))
bb=run(lambda e: e.ge(e.piece(ALL4),K)+radon(e,W1)+radon(e,W2))
d1=run(lambda e: e.ge(e.piece(ALL4),K)+radon(e,W1)); d2=run(lambda e: e.ge(e.piece(ALL4),K)+radon(e,W2))
# (c): not(W1 tot. cyclic) and not(W2 tot. cyclic) == Radon on both, i.e. (b).  Also check which sign the cyclic circuit has:
pos1=run(lambda e: e.ge(e.piece(ALL4),K)+[[l] for l in circ(e,W1)]); neg1=run(lambda e: e.ge(e.piece(ALL4),K)+[[-l] for l in circ(e,W1)])
print(f'V={V} b={b}: 4S>=16b-20 pattern {"SAT" if a else "UNSAT"} (control), 4S>=16b-19 {"SAT" if a2 else "UNSAT"}; with R(W1),R(W2): {"SAT" if bb else "UNSAT"}; '
      f'R(W1) only: {"SAT" if d1 else "UNSAT"}, R(W2) only: {"SAT" if d2 else "UNSAT"}; W1 circuit all + possible: {pos1}, all -: {neg1}', flush=True)
