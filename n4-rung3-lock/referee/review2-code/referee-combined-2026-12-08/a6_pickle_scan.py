# Referee A6: scan the packaged pickles for anything but plain containers before loading them (they are untrusted input).
import pickletools, sys, glob, collections
bad = collections.Counter(); n = 0
for f in sorted(glob.glob(sys.argv[1] + '/*.pkl')):
    n += 1
    for op, arg, pos in pickletools.genops(open(f, 'rb').read()):
        if op.name in ('GLOBAL', 'STACK_GLOBAL', 'REDUCE', 'INST', 'OBJ', 'NEWOBJ', 'NEWOBJ_EX', 'BUILD', 'EXT1', 'EXT2', 'EXT4', 'PERSID', 'BINPERSID'):
            bad[(op.name, str(arg))] += 1
print(n, 'pickles scanned; opcodes that can import or call:', dict(bad) or 'none')
