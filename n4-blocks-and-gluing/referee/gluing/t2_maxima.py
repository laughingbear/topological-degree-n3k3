# t2_maxima.py -- referee: exact max_T and max_{T'} of one-block shapes with the independent encoder (RC2), any shift of the block, any internal order.
# Usage: python3 t2_maxima.py out.jsonl "V:order" ...
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_enc as RE
MAXI = RE.maximise if os.environ.get('RC2') == '1' else RE.maximise2   # RC2=1: core-guided MaxSAT (slow for V >= 15); default: totalizer descent, CaDiCaL 1.5.3
out = sys.argv[1]
for spec in sys.argv[2:]:
    V, o = spec.split(':'); V = int(V); order = tuple(int(x) % V for x in o.split(',')); r = {'V': V, 'order': order, 'b': (V - 3) // 2}
    for fam in ('T', 'Tp'):
        t0 = time.time(); E = RE.Ref(V); (E.family_T if fam == 'T' else E.family_Tprime)(order); mx, chi = MAXI(E, RE.add_slots(E, order))
        r['max_' + fam] = mx; r['sec_' + fam] = round(time.time() - t0, 1)
    print(json.dumps(r), flush=True); open(out, 'a').write(json.dumps(r) + '\n')
