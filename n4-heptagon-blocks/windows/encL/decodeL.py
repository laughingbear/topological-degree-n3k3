# decode a CaDiCaL model of encoding L: re-check the GP relations of the encoded family literally and recompute sinks -> gain word
import sys, json, itertools
K = int(sys.argv[1]); mp = json.load(open(sys.argv[2])); val = {}
for line in open(sys.argv[3]):
    if line.startswith('v'):
        for x in map(int, line.split()[1:]):
            if x: val[abs(x)] = 1 if x > 0 else -1
var = {tuple(map(int, k.split(','))): v for k, v in mp['var'].items()}
def chi(t):
    s = tuple(sorted(t)); inv = sum(1 for x in range(4) for y in range(x+1, 4) if t[x] > t[y]); return val[var[s]] * (1 if inv % 2 == 0 else -1)
D = int(sys.argv[4]) if len(sys.argv) > 4 else 99; bad = 0; pts = list(range(8 + K))
for six in itertools.combinations(pts, 6):
    cs = [x for x in six if x >= 7]
    if cs and max(cs) - min(cs) > D: continue
    for sig in itertools.combinations(six, 2):
        p, q, r, s_ = [x for x in six if x not in sig]
        t = (chi(sig+(p, q))*chi(sig+(r, s_)), -chi(sig+(p, r))*chi(sig+(q, s_)), chi(sig+(p, s_))*chi(sig+(q, r)))
        bad += (t[0] == t[1] == t[2])
word = []
for q in range(K):
    g = 0
    for i in range(1, 6):
        G = (i, i+1, 7+q, 8+q); s = chi(G)
        if all(chi(G[:x] + (0,) + G[x+1:]) == -s for x in range(4)): g += s
    word.append(g)
print('GPviol', bad, 'word', ','.join(map(str, word)), 'sum', sum(word))
