"""Generic sweep: for each sphere of a list ask every degree d in [dlo, T] (T = trivial bound min_v #facets not
containing v; beyond T the query is trivially UNSAT) WITH and WITHOUT the link bound, record every answer.
usage: run_sweep.py <job> [solver] [dlo]
Writes out_sweep_<job>_<solver>.jsonl : one line per sphere {"i":..,"V":..,"E":..,"T":..,"link":{d:ans},"nolink":{d:ans}}"""
import sys, json, time, random
sys.path.insert(0, '/home/claude/referee')
from lib import *
from sat import Enc, gp_clauses
from multiprocessing import Pool

job = sys.argv[1]
solver = sys.argv[2] if len(sys.argv) > 2 else 'cadical153'
DLO = int(sys.argv[3]) if len(sys.argv) > 3 else 0


def items():
    if job == 'neigh10':
        return [(i, 10, F, 0) for i, F in enumerate(load('data/neighbourly_10.json'))]
    if job.startswith('neigh') and job[5:] in '6789':
        V = int(job[5:])
        return [(i, V, F, 0) for i, F in enumerate(load('data/neighbourly_%d.json' % V))]
    if job == 'upto9':
        S = load('data/spheres.json')
        return [('%d:%d' % (V, i), V, F, 0) for V in range(5, 10) for i, F in enumerate(S[str(V)])]
    if job in ('a3', 'sat8', 'sample10', 'e32_35'):
        S10 = load('data/spheres10.json.gz')
        if job == 'a3':
            idx = [i for i, F in enumerate(S10) if fvector(norm(F))[1] <= 31]
        elif job == 'e32_35':
            idx = [i for i, F in enumerate(S10) if 32 <= len(F) + 10 <= 35]
        elif job == 'sat8':
            idx = sorted(set(load('data/sat8_idx.json')) | {101272})
        else:
            idx = sorted(random.Random(2026).sample(range(len(S10)), 6000))
        return [(i, 10, S10[i], 0) for i in idx]
    raise SystemExit('unknown job')


def work(it):
    i, V, F, dlo = it
    dlo = DLO
    F = norm(F)
    e = Enc(V, F, solver=solver)
    T = min(sum(1 for G in F if v not in G) for v in range(V))
    res = {'i': i, 'V': V, 'E': fvector(F)[1], 'F': len(F), 'T': T, 'link': {}, 'nolink': {}}
    for d in range(T + 1, dlo - 1, -1):
        res['link'][d] = e.ask(d, link=True)
        res['nolink'][d] = e.ask(d, link=False)
    # the sign symmetry d -> -d of the relaxation, checked rather than assumed, on the same solver
    res['neg'] = {d: e.ask(d, link=True) for d in range(-1, -T - 2, -1)} if DLO == 0 else {}
    e.close()
    return res


if __name__ == '__main__':
    its = items()
    gp_clauses(its[0][1])
    t0 = time.time()
    out = open('/home/claude/referee/out_sweep_%s_%s%s.jsonl' % (job, solver, '_dlo%d' % DLO if DLO else ''), 'w')
    with Pool(2) as p:
        for k, r in enumerate(p.imap(work, its, chunksize=4)):
            out.write(json.dumps(r) + '\n')
            if k % 500 == 0:
                out.flush(); print(job, k, len(its), '%.0fs' % (time.time() - t0), flush=True)
    out.close()
    print(job, 'done', len(its), '%.0fs' % (time.time() - t0))
