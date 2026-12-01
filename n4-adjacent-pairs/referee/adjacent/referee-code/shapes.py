import itertools
def sparse_subsets(cands, V, kmax=None):
    """all subsets of cands with no two cyclically adjacent"""
    out = []
    for k in range(0, (kmax if kmax is not None else len(cands)) + 1):
        for Z in itertools.combinations(cands, k):
            s = set(Z)
            if all((z + 1) % V not in s for z in Z): out.append(Z)
    return out
def q_shapes(V, y, kmax=None):
    """Z of Theorem Q for the pair (y,y+1): sparse subsets of {y+4..y-3}"""
    return sparse_subsets([(y + i) % V for i in range(4, V - 2)], V, kmax)
