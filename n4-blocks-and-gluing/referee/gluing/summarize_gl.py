# summarize_gl.py -- table of the Gluing Lemma tests (logs/t1_gl_*.jsonl)
import json, glob
rows = {}
for fn in sorted(glob.glob('logs/t1_gl_[abv].jsonl')):
    for l in open(fn):
        r = json.loads(l); rows[(r['V'], json.dumps(r['pieces']), r['hypothesis_violated'])] = r
print('| V | pieces (in order) | max_T(U) ref / tp.py | Σ max_T′ | Σ max_T″ | Σ max_T (plain) | twisted piece maxima over T(U) vs max_T′ | GL | GL″ | plain-T gluing | split identity | χ^D ∈ T′ / T″ |')
print('|---|---|---|---|---|---|---|---|---|---|---|---|')
n = ok = 0
for k in sorted(rows):
    r = rows[k]; n += 1; ok += bool(r['GL_holds'] and r['split_identity'] and r['encoders_agree'] and r['piecewise_ok'])
    print(f"| {r['V']} | {' ; '.join(','.join(map(str, p)) for p in r['pieces'])}{' (hyp. violated)' if r['hypothesis_violated'] else ''} | {r['max_T_U']} / {r['tp_max_T_U']} | {r['sum_Tprime']} | {r['sum_Tpp']} | {r['sum_T']} | {r['piece_twisted_max_over_TU']} ≤ {r['piece_max_Tprime']} | {'✓' if r['GL_holds'] else '✗'} | {'✓' if r['GLpp_holds'] else ('–' if r['GLpp_holds'] is None else '✗')} | {'✓' if r['plain_T_gluing_holds'] else '✗'} | {'✓' if r['split_identity'] else '✗'} | {all(r['reoriented_satisfies_Tprime'])} / {r['reoriented_satisfies_Tpp']} |")
print(f'\n{n} shapes, all checks passed in {ok}')
