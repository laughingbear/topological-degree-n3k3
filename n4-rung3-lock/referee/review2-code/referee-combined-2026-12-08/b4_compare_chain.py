# Referee B4: entry-by-entry comparison of the referee's SAT-free chain (b4_chain.npz) with the package's chain
# (p247_chain.pkl, written by the package's own p247_chain.build() when p295_registers.py is run).
#   python3 b4_compare_chain.py /path/to/p247_chain.pkl
import sys, os, pickle, numpy as np
here = os.path.dirname(os.path.abspath(__file__)); Z = np.load(os.path.join(here, "b4_chain.npz"))
TAU, src, dst, w = Z["TAU"], Z["src"], Z["dst"], Z["w"]
D = pickle.load(open(sys.argv[1], "rb")); states, M = D["states"], D["M"]
mine = {tuple(int(x) for x in t): i for i, t in enumerate(TAU)}
print("six-point chirotopes: package", len(states), "referee", len(mine), "same set:", set(states) == set(mine))
remap = [mine[s] for s in states]
ref = {(int(a), int(b)): int(c) for a, b, c in zip(src, dst, w)}
pk = {(2 * remap[s] + (b == -1), 2 * remap[s2] + (b2 == -1)): wt for (s, b, s2, b2), wt in M.items()}
print("entries: package", len(pk), "referee", len(ref), "same keys:", pk.keys() == ref.keys(),
      "; entries with different weight:", sum(1 for k in pk if ref.get(k) != pk[k]))
