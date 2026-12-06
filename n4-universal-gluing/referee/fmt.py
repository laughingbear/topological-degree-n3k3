import json
def pcs(r): return ' | '.join(','.join(map(str, d['piece'])) for d in r['pieces']).replace('|', '∣')
def tw(r): return ', '.join(f"{d['twisted_max_in_T(U)']} → {d['max_G(piece)']}" for d in r['pieces'])
print("## t2 (exact)")
for l in open('logs/t2_glue.jsonl'):
    if not l.startswith('{'): continue
    r = json.loads(l)
    print(f"| {r['V']} | {pcs(r)} | {r['max_T(U)']} | {r['UG_bound']} | {tw(r)} | {'OK' if r['ok'] else 'VIOLATION'} |")
print("## t2b")
for l in open('logs/t2b_glue.jsonl'):
    if not l.startswith('{'): continue
    r = json.loads(l)
    mt = str(r['max_T(U)']) if r['max_T(U)'] is not None else f"≤ {r['max_T(U)_lower_or_open']} (cap)"
    print(f"| {r['V']} | {pcs(r)} | {mt} | {r['UG_bound']} | {'UNSAT' if r['S_U>=bound+1_UNSAT'] else 'SAT!'} | {tw(r)} | {'OK' if r['ok'] else 'VIOLATION'} |")
