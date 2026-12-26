import random
from geo import *
random.seed(7)
fail=0; tot=0; non33=0
for _ in range(300):
    pts=[[random.randint(-50,50) for _ in range(4)] for _ in range(7)]
    try: S=Shape(pts)
    except ValueError: continue
    tot+=1
    if any(len(A)!=3 for A in S.sp.values()): non33+=1
    if S.cyc_order(range(7)) is None: fail+=1
print("random 7-point sets:",tot," with some split not 3|3:",non33," cyclic order NOT found:",fail)
