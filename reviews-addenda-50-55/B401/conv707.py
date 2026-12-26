"""P707 section 9 table -> pattern file (all rho = argv[1])"""
import re,sys
for l in open('P707.md'):
    m=re.match(r'^(\d+) \| (\d+) \| ([\d, ]+) \| (.*)$',l)
    if not m: continue
    print('pattern',m[1]);print('nodes',m[2],m[3].strip());print('rho',sys.argv[1])
    for o in re.sub(r'S (\d+) (\d+)',r'S\1.\2',m[4]).split():
        if o[0]=='S': print('S',*o[1:].split('.'))
        elif o.startswith('mark'): r=re.match(r'mark-([pq])(\d+)\((\d+),(\d+)\)',o);print('M',*r.groups())
        elif o.startswith('surf'): print('H',o[5],*o[6:].split('.'))
        else:
            t,k=o.split(':');print('T',t[0],*t[1:].split('.'),k.replace('1@','1:'))
