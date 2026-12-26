# search the 10-corner pattern (any labelling) in real shapes, exact facets
import geo, comb, glob, sys
from pat10 import PAT
import multiprocessing as mp
def find(d3, V):
    D = {}
    for (p, q), L in d3.items(): D[(p, q)] = L; D[(q, p)] = L
    edges = list(D)
    def bt(i, mp_):
        if i == len(PAT): return True
        (e0, e1), L = PAT[i]
        for (p, q) in edges:
            m = dict(mp_); ok = True
            for s, t in ((e0, p), (e1, q)):
                if s in m and m[s] != t: ok = False; break
                if s not in m and t in m.values(): ok = False; break
                m[s] = t
            if not ok: continue
            img = D[(p, q)]
            # link must map onto img
            fixedL = [m[s] for s in L if s in m]
            if any(t not in img for t in fixedL): continue
            free = [s for s in L if s not in m]; avail = [t for t in img if t not in m.values()]
            from itertools import permutations
            for perm in permutations(avail, len(free)):
                m2 = dict(m); m2.update(zip(free, perm))
                if len(set(m2.values())) != len(m2): continue
                if bt(i+1, m2): return True
        return False
    return bt(0, {})
def job(a):
    name, P = a
    chi = geo.chirotope(P); F = geo.facets(chi, len(P)); r = comb.analyse(F, len(P))
    return name, find(r['d3'], len(P))
if __name__ == '__main__':
    tasks = []
    for fn in sys.argv[1:]:
        if 'E3_V' in fn:
            P = [[int(t) for t in ln.split()][:4] + [1] for ln in open(fn) if ln.strip() and not ln.startswith('#')]
            tasks.append((fn, P))
        else:
            for ln in open(fn):
                if ln.strip(): i, P = geo.parse_fraclist(ln); tasks.append((fn + ':' + i, P))
    with mp.Pool(2) as pool: res = pool.map(job, tasks, chunksize=20)
    print(len(res), 'shapes; pattern found in', sum(1 for _, f in res if f))
