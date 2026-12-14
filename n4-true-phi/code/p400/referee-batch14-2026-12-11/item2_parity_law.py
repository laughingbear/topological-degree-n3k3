"""Item 2 (OWN): exhaustive parity law of the two reviewed tables.
 blocks:  BT(c, ports, pr) = BT(c, ports, {}) + |pr| + [c = 2, 4 ports, |pr| = 4]   (mod 2)
 windows: WT(..., pr, sl, su) = WT(..., {}, 0, 0) + |pr| + [Sl not on cycle] sl + [Su not on cycle] su + odd   (mod 2),
          odd = 1 exactly for exception tiles {a3,b4}/{a4,b3} with both singletons and both ports on the cycle, both priced, sl = su = 1
usage: python3 item2_parity_law.py PKG LOG"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import ownlib as O
PKG, LOGF = sys.argv[1], sys.argv[2]; F = open(LOGF, 'w')
def log(s): print(s); F.write(s + '\n')
log('# command: python3 item2_parity_law.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
EXC = (frozenset({'a3', 'b4'}), frozenset({'a4', 'b3'}))
oddB = [k for k, v in bt.items() if (v - bt[(k[0], k[1], frozenset())] - len(k[2])) % 2]
log('blocks: %d keys; odd keys %d: %s' % (len(bt), len(oddB), [(k[0], sorted(k[1]), sorted(k[2])) for k in oddB]))
oddW = []
for k, v in wt.items():
    tile, sing, ports, pr, sl, su = k
    if (v - wt[(tile, sing, ports, frozenset(), 0, 0)] - len(pr) - ('Sl' not in sing) * sl - ('Su' not in sing) * su) % 2: oddW.append(k)
log('windows: %d keys; odd keys %d:' % (len(wt), len(oddW)))
for k in oddW: log('   tile %s sing %s ports %s priced %s sl %d su %d' % (sorted(k[0]), sorted(k[1]), sorted(k[2]), sorted(k[3]), k[4], k[5]))
exp = [k for k in wt if k[0] in EXC and k[1] == frozenset({'Sl', 'Su'}) and len(k[3]) == 2 and k[4] == 1 and k[5] == 1]
log('windows: odd keys == {exception tile, both singletons, both ports priced, sl = su = 1}: %s' % (set(oddW) == set(exp)))
log('consequence: for every labelling L, cost(L) = pi(P) + #odd faces(L) (mod 2), pi independent of L (singleton terms: S(s) not crossing'
    ' contributes sl to W(s) and su to W(s-1), i.e. mu_s + 1 - mu_s = 1; S(1), S(k) contribute 1).')
