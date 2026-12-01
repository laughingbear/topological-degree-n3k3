# Match the census against Firsching's 162,004 polytopal 10-vertex spheres (convex hulls of his realizations, qhull,
# nauty canonical forms).   python3 hulls.py firsching.txt.xz spheres10.json.gz OUT.json
import sys, os, re, json, gzip, lzma, time
from fractions import Fraction
import numpy as np
from scipy.spatial import ConvexHull
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spheres import canon
forms = set(); n = 0; bad = 0
for line in lzma.open(sys.argv[1], 'rt'):
    if not line.strip(): continue
    pts = re.findall(r'\[([^\[\]]+)\]', line.split(':', 1)[1])
    P = np.array([[float(Fraction(x.strip())) for x in p.split(',')] for p in pts]); assert P.shape == (10, 4)
    F = sorted({tuple(sorted(s)) for s in ConvexHull(P).simplices})
    if len({v for f in F for v in f}) != 10 or len(F) != len({tuple(sorted(s)) for s in ConvexHull(P).simplices}): bad += 1
    forms.add(canon(F, 10)); n += 1
print('realizations', n, '| distinct combinatorial types', len(forms), '| hulls with a non-vertex point', bad)
L = json.load(gzip.open(sys.argv[2]))
poly = [i for i, F in enumerate(L) if canon([tuple(sorted(f)) for f in F], 10) in forms]
print('census spheres that are polytopal:', len(poly), '| not:', len(L) - len(poly))
json.dump(poly, open(sys.argv[3], 'w')); P = set(poly)
for i in (101272, 107236, 107427, 128691, 57765, 15321, 75443, 76249): print(f'  #{i}:', 'polytopal' if i in P else 'NOT polytopal')
