"""Item 5: consistency of the summary logs with the numbers quoted in records 1-2 (E1, E3, E4, E2 run statistics)."""
import json, collections
P = '/home/claude/pkg/batch4-review-2026-12-10/code/p347/'
run1 = [json.loads(l) for l in open(P + 'run1/summary.jsonl')]
probe = [json.loads(l) for l in open(P + 'run1/probe_q.jsonl')]
run2 = [json.loads(l) for l in open(P + 'run2/summary.jsonl')]
print('=== E1 (record 1): 36 runs x 90 s, V = 9, 11, 13; 12,752,247 states; max excess <= 0; deg = D states min w = k; 390,391 / 121,174 / 42,861 atD states')
print('runs:', len(run1), ' modes x starts:', collections.Counter((r['V'], r['mode'], r['start']) for r in run1).most_common(3)[:1], '(each once?)', len(set((r['V'], r['mode'], r['start']) for r in run1)) == 36)
print('sum nvalid =', sum(r['nvalid'] for r in run1), ' sum nevals =', sum(r['nevals'] for r in run1), '(note nvalid = nevals + 1: the start state is counted)')
print('max of max_excess =', max(r['max_excess'] for r in run1), ' by V:', {V: max(r['max_excess'] for r in run1 if r['V'] == V) for V in (9, 11, 13)})
for V in (9, 11, 13):
    k = (V - 3) // 2; D = k * (k + 1) // 2
    rs = [r for r in run1 if r['V'] == V]
    natD = sum(r['n_atD'] for r in rs)
    wh = collections.Counter()
    for r in rs:
        for a, b in r['wmin_hist_atD'].items(): wh[int(a)] += b
    lvl = collections.defaultdict(int)
    for r in rs:
        for a, b in r['bylevel'].items(): lvl[int(a)] = max(lvl[int(a)], b)
    print(f'V={V}: atD states {natD}, wmin histogram {dict(wh)} (k={k}), max x by level {dict(sorted(lvl.items()))}  [record: V9 {{3:9,4:9,5:9,6:9}}, V11 {{8:15,9:16,10:16}}, V13 {{13:24,14:25,15:25}}]')
print('free-mode runs reaching x = k^2 (max_excess 0):', [(r['V'], r['start']) for r in run1 if r['mode'] == 'free' and r['max_excess'] == 0], ' <- record 1 says free mode "never reached x = k^2 from random or stored starts"; from thmc starts it did')
print('climb times (s) for constrained modes:', sorted(set(r['climb_s'] for r in run1 if r['mode'] != 'free' and r['climb_s'] is not None)))
print('runs that never reached the constraint (atD only?):', [(r['V'], r['mode'], r['start']) for r in run1 if r['climb_s'] is None])
print('\n=== P347b probe (record 1 section 2): deg = D states all q = 0: 9,854 / 2,797 / 1,060; D-1 states q in 1..5; tight D-1 at V = 9 with q = 5')
for p in probe: print('  ', p)
print('\n=== E2 (record 2 section 1): V = 13, 15, 17, 180 s, 4,329,685 states; best min fx 2 / 2 / 4; 10,358 states with min fx >= 3; control TH=2: 38,448 states')
fx = [r for r in run2 if r.get('kind') == 'fx']
print('fx runs:', len(fx), ' sum nvalid (all fx runs incl. TH=2 controls) =', sum(r['nvalid'] for r in fx), '; TH=3 only:', sum(r['nvalid'] for r in fx if r['TH'] == 3), '; TH=3 at V=13,15,17 by V:', {V: sum(r['nvalid'] for r in fx if r['TH'] == 3 and r['V'] == V) for V in (13, 15, 17)})
for r in fx: print(f"   V={r['V']} TH={r['TH']} start={r['start']:9s} nvalid={r['nvalid']} n_ok={r['n_ok']} n_hit={r['n_hit']} best_minfx={r['best_minfx']} best_deg={r['best_deg']} best_q={r['best_q']} best_fx={r['best_fx']}")
print('\n=== E3 (record 2 section 2 / CLAIMS): V = 15, 9 x 180 s, 3,609,268 states; 30,960 deg = D states all min w = 6; max x by level {18:34,19:35,20:36,21:36}; three runs never reached deg = D')
r1 = [r for r in run2 if r.get('kind') == 'r1']
print('runs:', len(r1), ' sum nvalid =', sum(r['nvalid'] for r in r1), ' sum n_atD =', sum(r['n_atD'] for r in r1))
wh = collections.Counter(); lvl = collections.defaultdict(int)
for r in r1:
    for a, b in r['wmin_hist_atD'].items(): wh[int(a)] += b
    for a, b in r['bylevel'].items(): lvl[int(a)] = max(lvl[int(a)], b)
print('wmin hist', dict(wh), ' max x by level (18..21):', {l: lvl[l] for l in (18, 19, 20, 21)}, ' max excess', max(r['max_excess'] for r in r1))
print('runs with n_atD = 0:', [(r['mode'], r['start']) for r in r1 if r['n_atD'] == 0])
print('\n=== E4 (record 2 section 3): q >= 1 hard, V = 9, 11, 13 x 2 seeds x 120 s, 2,624,611 states; deg = D never reached; max excess 0 with equality at D-1 for V = 9 and 13')
qt = [r for r in run2 if r.get('kind') == 'qtop']
print('runs:', len(qt), ' sum n_valid_q =', sum(r['n_valid_q'] for r in qt), ' sum nevals =', sum(r['nevals'] for r in qt))
for r in qt:
    k = (r['V'] - 3) // 2; D = k * (k + 1) // 2
    print(f"   V={r['V']} seed={r['seed']} start (deg,q)=({r['start_deg']},{r['start_q']}) n_topmixed={r['n_topmixed']} max_deg_q1={r['max_deg_q1']} (D-1={D-1}) max_excess={r['max_excess']} bylevel top={ {l: r['bylevel_q1'][l] for l in list(r['bylevel_q1'])[-2:]} }")
