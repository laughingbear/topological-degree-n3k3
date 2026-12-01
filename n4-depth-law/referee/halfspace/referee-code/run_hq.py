# wrapper to run the authors' hq.py unchanged (adds their code dir to sys.path)
import sys, runpy
d = sys.argv[1]; sys.path.insert(0, d); sys.argv = ['hq.py'] + sys.argv[2:]
runpy.run_path(d + '/hq.py', run_name='__main__')
