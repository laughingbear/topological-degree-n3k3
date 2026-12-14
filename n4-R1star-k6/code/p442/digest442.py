"""digest442.py (P442): one text digest of every driver output (out/*.jsonl, logs/*.log).  usage: python3 digest442.py > logs/digest.txt"""
import json, glob, os, re
from collections import Counter, defaultdict
def rows(f): return [json.loads(l) for l in open(f) if l.strip()]
print('== T1b step check'); print(open('logs/t1b_step.log').read().strip().splitlines()[-1])
r = rows('out/t1b.jsonl'); print(' by N:', sorted(Counter(x['N'] for x in r).items()), ' failures:', sum(not all(x['checks'].values()) for x in r),
      ' core:', sum(x['core'] for x in r), ' margin 0:', sum(x['margin'] == 0 for x in r), ' max margin:', max(x['margin'] for x in r))
print('== T1c corner block'); print(open('logs/t1c_block.log').read().strip())
print('== T2a validation'); L = open('logs/t2a_validate.log').read().strip().splitlines(); print('\n'.join(l for l in L if l.startswith('(a)') or l.startswith('(b)') or l.startswith('#')))
print('== the 69 (anat69)'); print(open('logs/anat69.log').read().strip())
print('== core-case models at N = 9 (anat)'); print(open('logs/anat_core_N9.log').read().strip())
print('== cmaxsat (first encoding, cadical153): per file')
for f in sorted(glob.glob('out/cmaxsat_N*.jsonl'), key=lambda s: (int(re.search(r'N(\d+)', s).group(1)), s)):
    r = rows(f); c = Counter({True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[x['sat']] for x in r)
    print(' ', f, dict(c), 'sum sec', round(sum(x.get('sec', 0) for x in r), 1), 'max sec', max(x.get('sec', 0) for x in r))
    for x in r:
        print('     ', x['kind'], 'a', x['a'], 'dx', x.get('dx', 0), {True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[x['sat']], x.get('sec'), 's',
              ('model X=%s L=%s gp_ok=%s %s' % (x.get('X0'), x.get('L1'), x.get('gp_ok'), x.get('mask'))) if x['sat'] else '')
print('== xcheck (second encoding, glucose4 DRAT + drat-trim)')
if os.path.exists('out/xc/xcheck.jsonl'):
    r = rows('out/xc/xcheck.jsonl'); byN = defaultdict(list)
    for x in r: byN[x['N']].append(x)
    for N in sorted(byN):
        xs = byN[N]; print('  N', N, 'records', len(xs), 'all glucose4 UNSAT:', all(x['res']['glucose4'][0] is False for x in xs),
                          'drat-trim:', dict(Counter(str(x['drat_trim']) for x in xs)), 'minisat22 UNSAT on', sum(1 for x in xs if x['res'].get('minisat22', [None])[0] is False), 'of', sum(1 for x in xs if 'minisat22' in x['res']))
        for x in xs: print('     ', x['kind'], 'a', x['a'], 'vars', x['vars'], 'clauses', x['clauses'], 'glucose4 s', x['res']['glucose4'][1], 'drat lines', x['res'].get('drat_lines'), x['drat_trim'])
print('== profiles g_N(a,b)')
for f in sorted(glob.glob('out/profile_N*.jsonl'), key=lambda s: int(re.search(r'N(\d+)', s).group(1))):
    for x in rows(f):
        if x.get('g') is None: print('  N', x['N'], 'a', x['a'], 'b', x['b'], 'bands infeasible' if x.get('feasible') is False else 'timeout')
        else: print('  N', x['N'], 'x', (x['xL'], x['xR']), 'g', x['g'], 'B-g', None, 'C_max margin', x['cmax_margin'], 'model (U,Phi,lL,lR,c)', (x['q']['U'], x['q']['phi'], x['q']['lL'], x['q']['lR'], x['q']['c']), x['mask'])
print('== core split')
for f in sorted(glob.glob('out/core_N*.jsonl'), key=lambda s: int(re.search(r'N(\d+)', s).group(1))):
    r = rows(f); n = r[0]['N'] - 1; Bn = ((n - 1) * (n - 1)) // 4
    for x in r: x['margin_thr'] = x['g'] - (Bn - max(x['a'] - n + 2, x['b'] - n + 2, 0))
    print(' ', f, 'cells', len(r), 'models in core case', sum(x['core'] for x in r), 'margin-0 core models', sum(x['core'] and x['margin'] == 0 for x in r), 'by c:', sorted(Counter(x['c'] for x in r).items()),
          'max over cells of [max Phi - (B - max(threshold x))]:', max(x['margin_thr'] for x in r), 'step deficits (model):', sorted(Counter(x['deficit'] for x in r).items()))
    for x in r: print('     pat', x['pat'], 'thr', (x['a'], x['b']), 'max Phi', x['g'], 'exact x', (x['xL'], x['xR']), 'kappa', x['kappa'], 'core', x['core'], 'step', x['step'], 'need', x['cmax_bound'], 'deficit', x['deficit'], 'margin', x['margin'], 'margin_thr', x['margin_thr'], x['mask'])
