# exact test of identity and both corner bounds on cyclic shapes with the extremal map (V odd)
import sys, math, random
sys.argv=[sys.argv[0],'0','0']; exec(open(__file__.replace('cyclic_test.py','check_identity.py')).read().split('if __name__')[0])
for n in (9,13,17,21):
    S=10**6
    P=[[round(S*f(k*2*math.pi*i/n)) for k in (1,2) for f in (math.cos,math.sin)] for i in range(n)]
    C=[[round(S*(-1)**i*f(k*math.pi*i/n)) for k in (1,3) for f in (math.cos,math.sin)] for i in range(n)]
    r=run(P,C); print(r, "cyclic value",(n-1)*(n-3)//8)
