# in a table of Z_2^n no copy of [3] in Z_K, K>=3: so Long's theorem gives p=2 there (brute force n=3)
import itertools as it
G=range(8);n=0
for r in it.permutations(G,3):
    for c in it.permutations(G,3):
        l=[[r[i]^c[j] for j in range(3)] for i in range(3)]
        if l[0][1]==l[1][0] and l[0][0]!=l[1][1]:n+=1
print('copies',n)
