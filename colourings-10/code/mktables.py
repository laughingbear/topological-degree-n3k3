import sys, os, json, gzip
PKG = sys.argv[1]; sys.path.insert(0, os.path.join(PKG, 'code'))
from common import orient, degrees, signed
L = json.load(gzip.open(os.path.join(PKG, 'data/spheres10.json.gz')))
EX = {e['name']: e for e in json.load(open(os.path.join(PKG, 'data/examples.json')))}
lab = '0123456789ab'
def tex(name, F, col, lutz):
    F = sorted(tuple(sorted(f)) for f in F); eps = orient(F); s = signed(F, eps, col); d = degrees(F, eps, col)[0]
    sg = 1 if d > 0 else -1
    fl = ', '.join(('\\underline{%s}' if s[f] == -sg else '%s') % ''.join(lab[v] for v in f) for f in F)
    return (f"\\paragraph{{{name}}} {len(col)} vertices, {len(F)} facets" + (f", Lutz's \\texttt{{manifold\\_3\\_10\\_{lutz}}}" if lutz else '') +
            f". Colouring $({','.join(str(c) for c in col)})$ of vertices ${','.join(lab[:len(col)])}$; $|\\deg| = {abs(d)}$." +
            f" Facets (minority facets underlined):\\\\\n{{\\small {fl}.}}\n")
lut = json.load(open(os.path.join(PKG, 'data/lutz_numbers.json')))
parts = []
for nm, i, s in (('$K_6$ (census \\#128691)', 128691, '0012341234'), ('$K_5$ (census \\#57765)', 57765, '0123442310'),
                 ('$S_1$ (census \\#107236)', 107236, '0012344321'), ('$S_2$ (census \\#107427)', 107427, '0012344231'),
                 ('$S_3$ (census \\#101272)', 101272, '0012343421')):
    parts.append(tex(nm, L[i], [int(c) for c in s], lut[str(i)]))
e = EX['v12_degree7']; parts.append(tex('$K_7$ (twelve vertices)', e['facets'], e['colouring'], None))
open('appendix_examples.tex', 'w').write('\n'.join(parts))
print('\n'.join(parts))
