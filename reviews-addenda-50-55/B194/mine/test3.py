# Recompute S14's test shapes A, B, D (points, maps, z read from S14Tests.lean) with my own program.
import re, ast
from degcheck import *
src = open('/home/claude/rv/B194/authors-files/S14-lean/lean/route-1/LeanShapes/S14Tests.lean').read()
def grab(name):
    m = re.search(r'def %s :[^=]*:= (.*)' % name, src)
    s = m.group(1).strip().replace('![', '[').replace('{', '[').replace('}', ']')
    return ast.literal_eval(s)
for L in 'ABD':
    P = grab('P' + L); T = grab('T' + L); Mp = grab('M' + L); z = grab('z' + L)
    X = [list(p) for p in P]; V = len(X)
    assert general_position(X)
    F = facets(X)
    used = set(i for t in F for i in t)
    E, M, E3, E4, E6, Odd = edge_stats(V, F)
    d = degree(X, F, Mp, z)
    print(L, "V", V, "F", len(F), "facets equal to authors' list:", sorted(F) == sorted(tuple(t) for t in T),
          "all corners:", len(used) == V, "E", E, "M", M, "E3", E3, "E4", E4, "Odd", Odd, "E6", E6, "deg", d)
    print("   six bounds:", six_bounds(V, M, E3, E4, Odd, d), " with 2|d|:", six_bounds(V, M, E3, E4, Odd, 2*d))
    if M == 0:
        print("   (12):", 192*abs(d) <= 32*V*V-112*V-10*E4-5*E6, " (12) with 2|d|:", 192*2*abs(d) <= 32*V*V-112*V-10*E4-5*E6)
# cyclic shapes: six bounds and (12)
for n in range(6, 13):
    X = [[i**k for k in range(5)] for i in range(n)]; F = facets(X)
    C = [[(-1)**i * i**k for k in range(4)] for i in range(n)]; z = [n**k for k in range(4)]
    d = degree(X, F, C, z); E, M, E3, E4, E6, Odd = edge_stats(n, F)
    print("cyc", n, "M", M, "E3", E3, "E4", E4, "E6", E6, "Odd", Odd, "d", d, all(six_bounds(n, M, E3, E4, Odd, d)),
          "(12)", 192*abs(d) <= 32*n*n-112*n-10*E4-5*E6, "slack(12)", 32*n*n-112*n-10*E4-5*E6 - 192*abs(d))
