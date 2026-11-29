"""Collects every answer of the referee's own encoder from the log files into one table (out_sat_summary.txt)."""
import re, collections
res = collections.OrderedDict(); times = collections.defaultdict(float)
for f in ['log_small.txt', 'log_p1.txt', 'log_p2.txt', 'log_p3.txt', 'log_p4.txt']:
    try:
        for line in open(f):
            m = re.match(r'REF V=(\d+) mode=(\w+) B=b([+-]\d+)=\S+ d=(-?\d+) solver=(\w+): (\w+) .*solve ([\d.]+)s', line)
            if m:
                k = (int(m[1]), m[2], int(m[3])); res.setdefault(k, {})[int(m[4])] = m[6]; times[k] += float(m[7])
    except FileNotFoundError: pass
def D(V): return (V - 1) * (V - 3) // 8 if V % 2 else (V - 2) * (V - 4) // 8
lines = []
for (V, mode, sh), r in sorted(res.items(), key=lambda kv: (kv[0][1], kv[0][2], kv[0][0])):
    ds = sorted(r); sat = [d for d in ds if r[d] == 'SAT']
    full = set(range(0, D(V) + 2)) <= set(ds)
    lines.append("mode=%-7s threshold=b%+d V=%2d  degrees run: %s  UNSAT: %d  SAT at d=%s  %s  (solve time %.0f s)" % (
        mode, sh, V, ("%d..%d" % (ds[0], ds[-1])) if ds == list(range(ds[0], ds[-1] + 1)) else ds, len(ds) - len(sat), sat or '-',
        'covers 0..D(V)+1' if full else 'PARTIAL range', times[(V, mode, sh)]))
open('out_sat_summary.txt', 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
