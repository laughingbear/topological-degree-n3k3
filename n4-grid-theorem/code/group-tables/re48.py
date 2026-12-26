from t5 import *
rg=random.Random(1);n=0
for V in(12,18,24,30,36,42,48):
    for k in range(4):
        E=make(V,rg)
        if V==48 and k==1:
            print(len(core2(E)))
            for s in range(11,16):
                R,m=realise(V,E,seed=s,sec=170);print(s,bool(R),m,flush=True)
                if R:raise SystemExit
