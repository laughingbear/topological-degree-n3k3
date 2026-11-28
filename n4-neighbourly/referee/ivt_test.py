"""Empirical illustration of the 'intermediate value' lemma (REVIEW.md, section N): along a generic path of vertex
maps the degree changes by at most 1 at a time.  Path: certificate map of sphere 73 (deg 8) -> random map -> reflected
certificate (deg -8), sampled at rational parameters, degrees exact (integer arithmetic after clearing denominators)."""
import sys, json, random
sys.path.insert(0, '/home/claude/referee')
from lib import *
rng = random.Random(11)
out = {}
for name in ('sphere73_deg8_X4', 'sphere943_deg8_X4', 'sphere74_deg8_X3'):
    c = load('certificates/%s.json' % name); F = norm(c['facets']); o = orient(F); C0 = c['C']
    C2 = [[-r[0]] + r[1:] for r in C0]
    R = [[rng.randint(-9, 9) for _ in range(4)] for _ in range(10)]
    N = 3000
    seq = []
    for A, B in ((C0, R), (R, C2)):
        for t in range(N + 1):
            C = [[(N - t) * A[v][i] + t * B[v][i] for i in range(4)] for v in range(10)]   # N * ((1-t/N) A + (t/N) B)
            # only facet minors matter for the degree; skip parameters where one vanishes
            if any(det4(*[C[g] for g in G]) == 0 for G in F):
                continue
            u = [1009, -2003, 3001, 4999]
            r = nk(F, o, C, u)
            if r is None:
                r = nk(F, o, C, [7, 1013, -2111, 331])
            seq.append(r[0])
    jumps = [abs(a - b) for a, b in zip(seq, seq[1:])]
    out[name] = {'samples': len(seq), 'degrees_visited': sorted(set(seq)), 'max_jump_between_consecutive_samples': max(jumps),
                 'number_of_jumps_gt1': sum(1 for j in jumps if j > 1)}
    print(name, out[name])
json.dump(out, open('/home/claude/referee/out_ivt_test.json', 'w'), indent=1)
