"""P422 (c) at N = 9: Lemma-G block check on the 2,639 tables.  usage: python c9_422.py"""
import json, sys; sys.path.insert(0, '.')
from b422 import max_blocks, Bn, Enc
E = Enc(9); tabs = [tuple(t) for t in json.load(open('out/b422_tables_N9.json'))]; B = Bn(8)
hard = [t for t in tabs if max_blocks(9, t, E.pairs) < -(-(sum(t) - B) // 2)]
open('out/c9_422.log', 'w').write('# command: python c9_422.py   (cwd p422/)\n(c) N = 9: %d tables, %d hard (fewer than need disjoint full 2x2 blocks)\n' % (len(tabs), len(hard)))
print(len(tabs), len(hard))
