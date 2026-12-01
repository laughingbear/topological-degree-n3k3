# Enumerate all simplicial 3-spheres with 5..9 vertices (flip closure, nauty) and write them for census.c.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spheres import enumerate_all
from common import write_txt
for V in range(5, 10):
    L = enumerate_all(V); write_txt(L, f'spheres{V}.txt'); print(V, len(L), flush=True)
