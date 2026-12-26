import pickle, itertools, random
from geo import *
random.seed(3)
S8=pickle.load(open('/tmp/r2_all8.pkl','rb'))
keys=set(frozenset(sp.items()) for sp in S8)
shapes=load_neighborly('../data/neighborly10_4inscribed.txt')
tot=0; miss=0
for i,pts in random.sample(shapes,60):
    S=Shape(pts)
    for N in random.sample(list(itertools.combinations(range(10),8)),10):
        perm=list(N); random.shuffle(perm); rel={c:j for j,c in enumerate(perm)}
        sp={}
        for T in itertools.combinations(N,6):
            A,B=S.split(T); TT=frozenset(rel[c] for c in T); AA=frozenset(rel[c] for c in A)
            sp[TT]=AA if min(TT) in AA else TT-AA
        tot+=1
        if frozenset(sp.items()) not in keys: miss+=1
print("real 8-corner split systems (random relabelling):",tot," not in the 32760 model structures:",miss)
