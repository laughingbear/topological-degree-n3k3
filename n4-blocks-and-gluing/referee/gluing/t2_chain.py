# t2_chain.py -- referee re-verification of B3'/B4' chains: T' step model = (R) dropped at both new points, T' end model = (R) dropped at its free point,
# i.e. the referee's tables (L1, WLR, R1). Compares with the bundle's RINF=1 tables (t2_bundle_tables.py output) and re-does the all-lengths check
# (brute force to n = 200 + period certificate) with target (SN n)//SD + CONST - f; negative control: CONST - 1 must fail for some case of a level.
# Also checks the bundle's tables WITHOUT RINF differ (so the switch matters) when given a second dump.
# Usage: U3=.. SLOPE=n/d/c python3 t2_chain.py bundle_tables_RINF1.json out.json case_file ...
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_chain as C
U = tuple(int(x) for x in os.environ['U3'].split(',')); SN, SD, CONST = (int(x) for x in os.environ['SLOPE'].split('/')); C.setup(U, SN, SD, CONST)
B = json.load(open(sys.argv[1])); assert B['RINF'] == '1'; NEGB = B['NEG']; nz = lambda x: C.NEG if x <= NEGB // 2 else x
m_par = (25 - len(C.shape(25)[0])) % 2; res = {'U': U, 'slope': [SN, SD, CONST], 'cases': []}; k = 0; t0 = time.time()
for fn in sys.argv[3:]:
    d = json.load(open(fn)); f = d['LEVEL']
    for c in d['cases']:
        cube = [(tuple(fq), s) for fq, s in c['cube']]; bits = [tuple(t) for t in c['bits']]; T = C.rtables(cube, bits, f); bt = B['cases'][k]; k += 1
        assert bt['file'] == os.path.basename(fn)
        eq = T['L1'] == [nz(x) for x in bt['T']['L']] and T['R1'] == [nz(x) for x in bt['T']['R']] and T['WLR'] == [[nz(x) for x in r] for r in bt['T']['W']]
        ok = C.rcheck(T['L1'], T['WLR'], T['R1'], f, m_par)
        C.CONST = CONST - 1; neg = C.rcheck(T['L1'], T['WLR'], T['R1'], f, m_par); C.CONST = CONST
        plainT_differs = (T['L0'], T['W0'], T['R0']) != (T['L1'], T['WLR'], T['R1'])
        res['cases'].append({'file': bt['file'], 'level': f, 'equal_bundle_RINF_tables': eq, 'ok': ok['ok'], 'min_slack': ok.get('min_slack'), 'control_minus1_ok': neg['ok'], 'T_tables_differ_from_Tprime': plainT_differs})
lv = sorted(set(c['level'] for c in res['cases']))
res['summary'] = {'ncases': k, 'all_equal_bundle': all(c['equal_bundle_RINF_tables'] for c in res['cases']), 'all_ok': all(c['ok'] for c in res['cases']),
                  'control_fails_per_level': {f: sum(1 for c in res['cases'] if c['level'] == f and not c['control_minus1_ok']) for f in lv},
                  'cases_per_level': {f: sum(1 for c in res['cases'] if c['level'] == f) for f in lv}, 'min_slack_per_level': {f: min(c['min_slack'] for c in res['cases'] if c['level'] == f) for f in lv}, 'sec': round(time.time() - t0, 1)}
json.dump(res, open(sys.argv[2], 'w'), indent=1); print(json.dumps(res['summary']))
