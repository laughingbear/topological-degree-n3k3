import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# The last step is pure sign logic.  Brute force over the signs it uses:
#  t1 = det(2,3,1,4) (= rho3), t0 = det(2,3,0,4), tp4 = det(0,1,4,2), s2,s3,s4,sm4,sm3,sm2, m1 = det(-3,-2,1,-1), m0 = det(-3,-2,0,-1), tm3 = det(-1,0,-3,1)
# hypotheses (from L4, L4', L5, L5'):  s2=s3=+, t1=-t0;  sm3=sm2=+, m1=-m0;  t1*tp4*s3=+, s4=-tp4;  tm3 = -p*sm3 with p = det(-1,0,-3,-2) = -m0, sm4 = tm3, sm4 = -s4 (odd V)
# claim: W1 circuit (t1, -t0, s3, tp4, s2) all + or W2 circuit (sm2, -tm3, sm3, m1, -m0) all +.
import itertools
bad=0; n=0
for t1,t0,tp4,s2,s3,s4,sm4,sm3,sm2,m1,m0,tm3 in itertools.product((1,-1),repeat=12):
    p=-m0
    hyp = s2==s3==1 and t1==-t0 and sm3==sm2==1 and m1==-m0 and t1*tp4*s3==1 and s4==-tp4 and tm3==-p*sm3 and sm4==tm3 and sm4==-s4
    if not hyp: continue
    n+=1
    w1 = all(v==1 for v in (t1,-t0,s3,tp4,s2)); w2 = all(v==1 for v in (sm2,-tm3,sm3,m1,-m0))
    if not (w1 or w2): bad+=1
    print('assignment',dict(t1=t1,t0=t0,tp4=tp4,s4=s4,sm4=sm4,m1=m1,m0=m0,tm3=tm3),'W1 cyclic' if w1 else '', 'W2 cyclic' if w2 else '')
print('assignments satisfying the hypotheses:',n,' without a totally cyclic window:',bad)
