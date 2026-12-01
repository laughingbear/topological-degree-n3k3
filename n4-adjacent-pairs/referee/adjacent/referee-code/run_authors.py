# runs one of the authors' scripts unchanged (argv[1] = code dir, argv[2] = script, rest = its args), from my own directory
import sys, runpy
d, s = sys.argv[1], sys.argv[2]; sys.path.insert(0, d); sys.argv = [s] + sys.argv[3:]
runpy.run_path(d + '/' + s, run_name='__main__')
