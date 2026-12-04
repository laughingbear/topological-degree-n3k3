# r5_text.py -- referee check R5: the record's text against the machine files.
#  (a) the case table of section 7 of the record == cover.json == certificate_branch.json (arc, cube, extra bits, k0);
#  (b) where the period test fails before k0, and where minus infinity occurs (wording of section 5);
#  (c) tallies of the author's and the Opus logs quoted in section 8 and in the prompt.
# Run: python3 -I r5_text.py <record.md> <cover.json> <certificate_branch.json> <author logs dir> <opus-checks dir>
import sys, json, re, collections
md, cover, cert = open(sys.argv[1], encoding='utf-8').read(), json.load(open(sys.argv[2])), json.load(open(sys.argv[3])); LOG, OP = sys.argv[4], sys.argv[5]
NM = {'V−1': 'ym', '0': 'y', '1': 'x', '2': 'xp', 't−1': 'tm', 't': 't', 't+1': 'tp'}; ROWS = {frozenset(x) for x in (('ym', 'y', 'x'), ('y', 'x', 'xp'), ('tm', 't', 'tp'))}
rows = re.findall(r'^\| (E\d+|O\d+) \| (\d) \| (.*?) \| (.*?) \| (\d) \|$', md, flags=re.M); assert len(rows) == 25, len(rows)
bad = 0
for name, arc, cube, bits, k0 in rows:
    par = 'even' if name[0] == 'E' else 'odd'; i = int(name[1:]) - 1; cc = cert['cases'][par][i]; cv = cover[par]['cases'][i]
    cu = {(frozenset(NM[a] for a in body.split(',')), 1 if sg == '+' else -1) for sg, body in re.findall(r'([+−])\(([^)]*)\)', cube)}
    bt = set() if bits.strip() == '—' else {frozenset(NM[a] for a in body.split(',')[:-1]) for body in re.findall(r'\(([^)]*)\)', bits)}
    assert all(body.split(',')[-1] == 'j' for body in re.findall(r'\(([^)]*)\)', bits))
    for src, c in (('certificate', cc), ('cover', cv)):
        cu2 = {(frozenset(f), s) for f, s in c['cube']}; bt2 = {frozenset(b) for b in c['bits']} - ROWS
        k = c['all_lengths']['k0'] if src == 'certificate' else c['k0']
        ok = (cu == cu2 and bt == bt2 and int(arc) == c['arc'] and int(k0) == k and ROWS <= {frozenset(b) for b in c['bits']})
        if not ok: bad += 1; print('MISMATCH', name, src, 'cube' if cu != cu2 else '', 'bits' if bt != bt2 else '', 'arc' if int(arc) != c['arc'] else '', 'k0' if int(k0) != k else '')
print('(a) section 7 table vs cover.json and certificate: 25 rows,', bad, 'mismatches; cube sizes', sorted(collections.Counter(len(c['cube']) for c in cert['cases']['even']).items()))

NEG = -10**5
def vm(v, A): return [max([v[i] + A[i][j] for i in range(len(v)) if v[i] > NEG and A[i][j] > NEG] or [-10**6]) for j in range(len(A[0]))]
print('(b) period test before k0, and minus infinity:')
for par in ('even', 'odd'):
    for i, c in enumerate(cert['cases'][par]):
        T = c['tables']; v = T['L'] if par == 'odd' else vm(T['L'], T['W']); k0 = c['all_lengths']['k0']
        for k in range(k0 + 1):
            w = vm(vm(v, T['W']), T['W'])
            fin = sum(1 for a, b in zip(w, v) if a > NEG and b > NEG and a > b + 3); inf = sum(1 for a, b in zip(w, v) if a > NEG and b <= NEG)
            both = sum(1 for a, b in zip(w, v) if a <= NEG and b <= NEG); leftonly = sum(1 for a, b in zip(w, v) if a <= NEG and b > NEG)
            if fin or inf or both or leftonly:
                print('   ', ('E' if par == 'even' else 'O') + str(i + 1), 'k =', k, '(k0 = %d)' % k0, '| finite violations', fin, '| finite-over-minus-infinity violations', inf,
                      '| components minus infinity on both sides', both, '| minus infinity on the left only', leftonly)
            v = w
print('(c) tallies:')
r = [json.loads(l) for l in open(LOG + '/p66_direct_max.jsonl')]; cl = [x for x in r if x['class'] != 'unclaimed']
print('    p66_direct_max: V', min(x['V'] for x in r), '-', max(x['V'] for x in r), '| even', sum(x['class'] == 'even' for x in r), 'all equal', all(x['equal'] for x in cl if x['class'] == 'even'),
      '| odd', sum(x['class'] == 'odd' for x in r), 'all equal', all(x['equal'] for x in cl if x['class'] == 'odd'), '| unclaimed 3b - max', sorted(collections.Counter(x['3b - max_S'] for x in r if x['class'] == 'unclaimed').items()),
      '| pieces at their targets', all(x['max_FIX'] == 2 and x['max_ARC1'] == x['tgt(n)'] and x['max_ARC2'] == x['tgt(m)'] for x in cl), '| max pair - 2b', sorted(collections.Counter(x['max_pair - 2b'] for x in r).items()))
prof = collections.Counter((x['class'], tuple(x['max_pair - 2b at d'][str(d)] for d in range(6))) for x in cl if 'max_pair - 2b at d' in x and x['V'] >= 11)
print('    pair profile d = 0..5 (V >= 11):', dict(prof))
r = [json.loads(l) for l in open(LOG + '/p75_direct_cpsat.jsonl')]; print('    p75_direct_cpsat rows', len(r), 'keys', sorted(r[0].keys()))
try:
    print('    p75: V', min(x['V'] for x in r), '-', max(x['V'] for x in r), collections.Counter((x.get('class'), x.get('equal')) for x in r), 'd values (even):', collections.Counter(x.get('d') for x in r if x.get('class') == 'even'))
except Exception as e: print('    p75 tally failed:', e)
print('    p76 log:', open(LOG + '/p76_sampled_models.log').read().strip().splitlines()[-1])
r = [json.loads(l) for l in open(OP + '/p80_myenc.jsonl')]; print('    opus p80 rows', len(r), 'keys', sorted(r[0].keys())); print('    opus p80 first row', r[0])
