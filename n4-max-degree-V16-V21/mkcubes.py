# usage: mkcubes.py base.cnf v1,v2,v3,v4 outdir -> 16 cube CNFs = base + unit clauses for every sign vector (exhaustive by construction)
import sys, itertools
base, vs, out = sys.argv[1], [int(x) for x in sys.argv[2].split(',')], sys.argv[3]
L = open(base).read().split('\n', 1); h = L[0].split(); nv, nc = int(h[2]), int(h[3]); body = L[1]
for bits in itertools.product((1, -1), repeat=len(vs)):
    name = out + '/cube_' + ''.join('p' if b > 0 else 'm' for b in bits) + '.cnf'
    with open(name, 'w') as f:
        f.write(f'p cnf {nv} {nc + len(vs)}\n'); f.write(body if body.endswith('\n') else body + '\n')
        for b, v in zip(bits, vs): f.write(f'{b * v} 0\n')
print(2 ** len(vs), 'cubes')
