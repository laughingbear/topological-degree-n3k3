# C4(a): tampered leaves must be rejected, by the project's checker (verify_leaves.py, unchanged) and by the referee encoder.
# Kinds: T1 phi lowered by 1 at the K-class of a tight edge (edge found by the referee encoder at P-1, decoded);
#        T2 phi raised by 1 at the J-class of that edge;  T3 class list shortened (fs level lowered by one, same phi table);
#        T4 cube widened (last literal dropped);  T5 one leaf deleted;  T6 one cube literal flipped.
import sys, json, os, subprocess, itertools, random
sys.path.insert(0, '/home/claude/review42/work/scripts')
import my9
from c3b_run import tr, solve, cls
W = '/home/claude/review42/work'; D = '/home/claude/review42/docs/p496work'
CAD = W + '/tools/cadical/build/cadical'; DT = W + '/tools/drat-trim/drat-trim'
FN = D + '/runs/cert32/leaves_3_2_pp.jsonl'
L = [json.loads(l) for l in open(FN)]; hdr = L[0]; leaves = L[1:]
random.seed(99)
cand = [i for i, x in enumerate(leaves) if x['nH'] > 0 and x['fs'] in (1, 2, 3)]
pick = random.sample(cand, 8)
def proj_check(leaflist, tag, root=None):
    h = dict(hdr)
    if root is not None: h['root'] = root
    fn = f'{W}/c4/tamper_{tag}.jsonl'
    with open(fn, 'w') as f:
        f.write(json.dumps(h) + '\n'); f.write(''.join(json.dumps(x) + '\n' for x in leaflist))
    r = subprocess.run(['python3', '-B', D + '/src/verify_leaves.py', fn, f'{W}/c4/tw_{tag}', CAD, DT, '1'],
                       capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=D + '/src'))
    part = 'OK' if 'heptagon sign vectors satisfying root cube' in r.stdout and r.stdout.split('(empty = all 2^35):')[1].split()[0] == 'OK' else 'FAILED'
    res = [l.split()[-3] + ' ' + l.split()[-2] for l in open(f'{W}/c4/tw_{tag}/verify_0_{len(leaflist)}.log') if l.startswith('batch')] if leaflist else []
    return part, res
def my_check(x):
    FS = hdr['FSLIST'][x.get('fs', 0)]
    B = my9.leaf_violation_cnf([tr(l) for l in x['cube']], {int(c): int(v) for c, v in x['phi']}, FS, hdr['P'], hdr['Q'])
    return solve(B, 'tamper', False)[0]
out = []
for i in pick:
    x = leaves[i]; FS = hdr['FSLIST'][x['fs']]; phi = {c: v for c, v in x['phi']}
    B = my9.leaf_violation_cnf([tr(l) for l in x['cube']], phi, FS, hdr['P'] - 1, hdr['Q'])
    res, _, model = solve(B, 'tctl', False)
    if model is None: out.append(f'leaf {i}: no tight edge (ctrl {res}); skipped'); continue
    sig = {v: model[v] for v in range(1, my9.NSIGN + 1)}
    cJ, cK = cls(sig, FS, 7), cls(sig, FS, 8)
    rows = []
    if phi.get(cK, 0) >= 1 and cK != cJ:
        t1 = dict(x); p1 = dict(phi); p1[cK] -= 1; t1['phi'] = [[c, v] for c, v in p1.items() if v > 0]
        rows.append(('T1 phi(K-class of tight edge) - 1', t1))
    if cK != cJ:
        t2 = dict(x); p2 = dict(phi); p2[cJ] = p2.get(cJ, 0) + 1; t2['phi'] = [[c, v] for c, v in p2.items()]
        rows.append(('T2 phi(J-class of tight edge) + 1', t2))
    t3 = dict(x); t3['fs'] = x['fs'] - 1
    t3['phi'] = [[c, v] for c, v in x['phi'] if c < 2 ** len(hdr['FSLIST'][x['fs'] - 1])]  # drop classes that no longer exist
    rows.append(('T3 class list shortened by one level', t3))
    for name, t in rows:
        part, pr = proj_check([t], f'{i}_{name[:2]}')
        out.append(f'leaf {i} (depth {len(x["cube"])}, fs {x["fs"]}): {name}: project checker {pr}, referee encoder {my_check(t)}')
    # untampered reference
    part, pr = proj_check([x], f'{i}_ref'); out.append(f'leaf {i}: untampered: project checker {pr}, referee encoder {my_check(x)}')
    print('\n'.join(out[-len(rows) - 1:]), flush=True)
# partition tampering on the full pp file (partition check only; no SAT: run with an empty batch range)
def part_only(leaflist, tag):
    h = dict(hdr); fn = f'{W}/c4/ptamper_{tag}.jsonl'
    with open(fn, 'w') as f:
        f.write(json.dumps(h) + '\n'); f.write(''.join(json.dumps(x) + '\n' for x in leaflist))
    r = subprocess.run(['python3', '-B', D + '/src/verify_leaves.py', fn, f'{W}/c4/pw_{tag}', CAD, DT, '20', '0', '0'],
                       capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=D + '/src'))
    line = [l for l in r.stdout.splitlines() if 'exact partition' in l][0]
    r2 = subprocess.run(['python3', W + '/scripts/partition_check.py', fn], capture_output=True, text=True)
    mine = [l for l in r2.stdout.splitlines() if 'EXACT PARTITION' in l][0].split('EXACT PARTITION:')[1].strip()
    return line.split(':')[-1].strip(), mine
j = pick[0]
t4 = [dict(x) for x in leaves]; t4[j] = dict(t4[j]); t4[j]['cube'] = t4[j]['cube'][:-1]
t5 = leaves[:j] + leaves[j + 1:]
t6 = [dict(x) for x in leaves]; t6[j] = dict(t6[j]); t6[j]['cube'] = t6[j]['cube'][:-2] + [-t6[j]['cube'][-2], t6[j]['cube'][-1]]
t7 = leaves + [leaves[j]]
for name, t in (('T4 cube widened', t4), ('T5 leaf deleted', t5), ('T6 cube literal flipped', t6), ('T7 leaf duplicated', t7), ('untampered', leaves)):
    a, b = part_only(t, name[:2])
    out.append(f'{name}: project partition check {a}; referee partition check {b}'); print(out[-1], flush=True)
open(W + '/logs/c4_tamper.log', 'w').write('\n'.join(out) + '\n')
