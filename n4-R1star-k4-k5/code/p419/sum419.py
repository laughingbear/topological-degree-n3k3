"""P419 summary.  usage: python p419/sum419.py   (cwd work/)"""
import json, re
L = open('p419/out/sum419.log', 'w')
def log(*a): s = ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n')
log('# command: python p419/sum419.py   (cwd work/)')
for t, k in (('B1', 5), ('B2', 5), ('B3', 6)):
    s = json.load(open('p419/out/state_%s.json' % t)); R = [json.loads(l) for l in open('p419/out/h419_%s_results.jsonl' % t)]
    kinds = {}
    for r in R: kinds[r['kind']] = kinds.get(r['kind'], 0) + 1
    log('%s (k = %d, k^2 %d): steps %d, elapsed %.0f s, LPs solved %d, restarts %d, best (U>k^2, LP, U) %s, violations %d, result lines %s, LP = k^2 with U > k^2 at U = %s'
        % (t, k, k * k, s['steps'], s['elapsed'], s['extra']['nlp'], s['extra']['restarts'], s['best'], s['viol'], kinds, sorted(map(int, s['extra']['eqU']))))
txt = open('p419/out/walkLPX_N12_s41901.log').read()
last = [l for l in txt.splitlines() if l.startswith('restart')][-1]
log('B4 (walkLP417 X 12, P417 code): died at 722 s with "No space left on device" (prereg P419 NOTE 3); last progress line: ' + last)
log('B4 EXCESS lines: %d' % txt.count('EXCESS'))
