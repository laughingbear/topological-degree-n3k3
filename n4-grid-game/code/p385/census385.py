"""P385 census: blocks-and-runs form exactness, game_m for connected structures, counting form (C''), parity.
usage: python3 census385.py STATES.json OUT.json LOG PART/NPARTS [MFULL_CAP] [NRAND]
States with more than MFULL_CAP priced facets: structures of <= 6 facets only (game_m for m > 6 not computed), exact game from game_dp."""
import sys, os, json, time, random, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import face385 as F, census378 as C
W = F.W; I = F.I
CAP = 14
MS = range(1, 9)
def analyse(fc, game, rng, nrand):
    k = fc.k; A = fc.A; taus = fc.taus
    r = dict(k=k, U0=fc.U0, game=game, ntaus=len(taus), asym=fc.asym, runs=[len(x) for x in fc.runs])
    ok = (fc.cost([]) == fc.reviewed_cost([]) == fc.U0)
    gm, lab, _ = C.game_milp(A, k); S = [Q for Q in taus if lab[Q]]
    ok_opt = (fc.cost(S) == gm == game)
    ok_rand = all(fc.cost(T) == fc.reviewed_cost(T) for T in ([Q for Q in taus if rng.random() < 0.5] for _ in range(nrand)))
    r.update(ok_empty=ok, ok_opt=ok_opt, ok_rand=ok_rand)
    capped = len(taus) > CAP; r['capped'] = capped
    mfull = 6 if capped else len(taus)                     # above CAP facets: structures of <= 6 facets only
    structs = fc.structures(mfull)
    r['nneg'] = len(structs)
    r['odd'] = sum(1 for s in structs if s[1] % 2); r['odd_noexc'] = sum(1 for s in structs if s[1] % 2 and not s[3])
    v, sel = fc.pack(structs); r['game_full'] = None if capped else fc.U0 + v
    r['best'] = sorted([(len(s[0]), s[1]) for s in sel])
    jn = []
    for s in sel:
        cnt = collections.Counter()
        for i in s[0]:
            for n in fc.ends[taus[i]]: cnt[n] += 1
        for n, c in cnt.items():
            if c >= 3: jn.append([('B%d' % A[n[1]]['c']) if n[0] == 'B' else 'R', c])
    r['junctions'] = jn
    gmv = {}; nu = {}
    for m in MS:
        if capped and m > mfull: gmv[m] = nu[m] = None; continue
        sm = [s for s in structs if len(s[0]) <= m]
        gmv[m] = fc.U0 + fc.pack(sm)[0]; nu[m] = fc.pack(sm, 'count', -2)[0]
    r['game_m'] = gmv; r['nu2_m'] = nu
    r['m_le0'] = next((m for m in MS if gmv[m] is not None and gmv[m] <= 0), None) if fc.U0 > 0 else 0
    r['m_eq'] = next((m for m in MS if gmv[m] is not None and gmv[m] == game), None)
    return r
if __name__ == '__main__':
    st, outj, logf, part = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    CAP = int(sys.argv[5]) if len(sys.argv) > 5 else 14; NR = int(sys.argv[6]) if len(sys.argv) > 6 else 20
    a, b = map(int, part.split('/'))
    log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n'); log.flush()
    rows = json.load(open(st))['kept']; res = []; tal = collections.Counter(); t0 = time.time(); TIX = {}; rng = random.Random(385 + a)
    for j, row in enumerate(rows):
        if j % b != a: continue
        N = row['N']; tix = TIX.setdefault(N, W.tix_of(N))
        fc = F.Face(np.array(row['chi'], dtype=np.int8), N, tix)
        r = analyse(fc, int(row['game']), rng, NR); r.update(set=row['set'], src=row['src'], idx=row['idx'], N=N)
        res.append(r)
        tal['states'] += 1; tal['U0 matches'] += (r['U0'] == row['U0'])
        for key in ('ok_empty', 'ok_opt', 'ok_rand'): tal[key] += r[key]
        tal['asym'] += r['asym'] > 0; tal['capped'] += r['capped']; tal['game_full == game'] += r['game_full'] == r['game']
        if r['capped']: tal['capped: game_6 == game'] += r['game_m'][6] == r['game']; tal['capped with U0 > 0'] += r['U0'] > 0
        tal['odd negative structures'] += r['odd']; tal['odd without exception window'] += r['odd_noexc']
        if r['U0'] > 0:
            tal['U0 > 0'] += 1
            for m in MS:
                if r['game_m'][m] is None: continue
                tal['game_%d <= 0' % m] += r['game_m'][m] <= 0
                tal['U0 <= 2 nu2_%d' % m] += r['U0'] <= 2 * r['nu2_m'][m]
            tal['m_le0=%s' % r['m_le0']] += 1
        tal['m_eq=%s' % r['m_eq']] += 1
        if len(res) % 500 == 0: log.write('%d states %.0fs\n' % (len(res), time.time() - t0)); log.flush()
    log.write(json.dumps(dict(sorted(tal.items()))) + '\n'); log.write('elapsed %.0f s\n' % (time.time() - t0)); log.close()
    json.dump(dict(argv=sys.argv, rows=res), open(outj, 'w')); print(dict(tal), '%.0fs' % (time.time() - t0))
