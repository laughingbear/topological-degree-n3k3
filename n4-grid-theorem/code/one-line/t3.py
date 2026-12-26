import itertools
from t2 import pak
from circ import *
pos,mem=pak(7)
for T in itertools.combinations(mem,3):
    if circle_nf(T,pos):
        sh=[tuple('tjk'[x] for x in range(3) if a[x]==b[x]) for a,b in itertools.combinations(T,2)]
        if sum(map(len,sh))>=2: print([(i-7,j,k) for i,j,k in T],sh)
