import itertools
c=set()
for p in itertools.permutations('0123'):
  r=tuple(str(3-int(a)) for a in p); c.add(min(p,r))
print(sorted(''.join(x) for x in c))
