import sys, random, json, time
sys.path.insert(0,'.')
from t5 import *
rng = random.Random(1)
for lab,P in [('screwE10', screw(10,4,3,rng)), ('rand8', randP(8,rng)), ('dbl7', doubled(7,7,rng,1e-2,'next',base=rec(7,rng)))]:
    t=time.time()
    try: r = run(lab,P,rng)
    except Degenerate: print('deg'); continue
    print(json.dumps(r)); print(time.time()-t)
