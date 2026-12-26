import geo, random
from itertools import combinations
random.seed(7)
lines = open('../data/neighborly11_4inscribed.txt').readlines()
bad = 0; tot = 0
def split(chi, six):
    s = sorted(six); sg = {}
    for i in range(6): sg[s[i]] = (-1)**(i+1) * chi[tuple(s[:i]+s[i+1:])]
    return frozenset(e for e in s if sg[e] == sg[s[0]])
for ln in random.sample(lines, 40):
    _, P = geo.parse_fraclist(ln); chi = geo.chirotope(P)
    for seven in random.sample(list(combinations(range(11), 7)), 30):
        for T in combinations(seven, 3):
            Q = [e for e in seven if e not in T]
            cnt = 0
            for q in Q:
                six = set(T) | (set(Q) - {q}); sp = split(chi, six)
                if sp == frozenset(T) or sp == frozenset(six - set(T)): cnt += 1
            tot += 1; bad += cnt % 2
print('PL instances', tot, 'odd (violations)', bad)
