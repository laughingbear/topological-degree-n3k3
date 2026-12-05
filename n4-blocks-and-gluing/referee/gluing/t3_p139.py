# t3_p139.py -- referee: reproduce p139a-type numbers (max_T(B) and max_{T''}(B; A)) with the independent encoder; usage: python3 t3_p139.py out.jsonl "V:A:B" ...
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_enc as RE
for spec in sys.argv[2:]:
    V, A, B = spec.split(':'); V = int(V); A = tuple(int(x) for x in A.split(',')); B = tuple(int(x) for x in B.split(','))
    r = {'V': V, 'A': A, 'B': B}
    for name, drop in (('T', ()), ('Tpp', A)):
        E = RE.Ref(V); E.family_T(B, drop=drop); r['max_' + name] = RE.maximise2(E, RE.add_slots(E, B))[0]
    E = RE.Ref(V); E.family_T(B, drop=A); r['max_Tpp_twisted_by_A'] = RE.maximise2(E, RE.add_slots(E, B, extra=A))[0]     # B's fans twisted by A: must equal max_Tpp
    print(json.dumps(r), flush=True); open(sys.argv[1], 'a').write(json.dumps(r) + '\n')
