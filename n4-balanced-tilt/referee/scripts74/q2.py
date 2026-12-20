import sys, random, traceback
sys.path.insert(0,'.')
from t5 import *
rng = random.Random(1)
P = randP(8,rng)
try: run('r',P,rng)
except Degenerate: traceback.print_exc()
