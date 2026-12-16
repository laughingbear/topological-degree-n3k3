# Decode a model of myenc.py and re-check it literally: every uniform 3-term GP relation of every span-1 6-subset; sinks recomputed.
import sys, json, itertools
from myenc import perm_sign
cnf, model = sys.argv[1], sys.argv[2]; k = int(sys.argv[3]); span = int(sys.argv[4]) if len(sys.argv) > 4 else 1
mp = json.load(open(cnf + '.map.json'))
val = set()
for line in open(model):
    if line.startswith('v'): val |= {int(x) for x in line.split()[1:] if int(x) > 0}
X = {tuple(map(int, s.split(','))): (1 if v in val else -1) for s, v in mp['X'].items()}
def chi(t):
    return perm_sign(t) * X[tuple(sorted(t))]
viol = 0; n = 0
for six in itertools.combinations(range(8 + k), 6):
    cs = [p for p in six if p >= 7]
    if cs and max(cs) - min(cs) > span: continue
    for a, b in itertools.combinations(six, 2):
        x, y, z, w = [p for p in six if p not in (a, b)]
        t = {chi((a,b,x,y)) * chi((a,b,z,w)), -chi((a,b,x,z)) * chi((a,b,y,w)), chi((a,b,x,w)) * chi((a,b,y,z))}
        n += 1; viol += (len(t) == 1)
word = []
for q in range(1, k + 1):
    J, K = 6 + q, 7 + q; g = 0
    for r in range(1, 6):
        G = (r, r + 1, J, K); s = chi(G)
        if all(chi(G[:i] + (0,) + G[i+1:]) == -s for i in range(4)): g += s
    word.append(g)
print(f"relations checked {n}, violations {viol}; gain word {word}; total {sum(word)}")
