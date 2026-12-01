import glob, re
def load(V,h):
    out={}
    try:
        for l in open(f'logs/p_{V}_{h}.txt'):
            m=re.match(r'\s+V=\d+ h=\d+ U=\(([\d, ]+)\): max sum = h\*b - (\w+)',l)
            if m: out[tuple(int(x) for x in m.group(1).replace(' ','').split(',') if x)]=None if m.group(2)=='None' else int(m.group(2))
    except FileNotFoundError: pass
    return out
def gaps(U,V): U=sorted(U); return tuple((U[(i+1)%len(U)]-U[i])%V or V for i in range(len(U)))
tot = viol = tight = 0; worst = {}
for f in sorted(glob.glob('logs/p_*_*.txt')):
    V, h = map(int, re.findall(r'p_(\d+)_(\d+)', f)[0]); b = (V - 3) // 2
    for U, D in load(V, h).items():
        if D is None or min(gaps(U, V)) < 2: continue
        val = h * b - D; bound = h * (V - 2 - h) // 2; tot += 1
        if val > bound: viol += 1; print('VIOLATION', V, h, U, val, bound)
        tight += val == bound
print(f'sparse types (no two adjacent) in the survey so far: {tot}; pattern-only max above floor(h(V-2-h)/2): {viol}; equal to it: {tight}')
