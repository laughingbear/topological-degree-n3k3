cd /data/p443; export P442_PK=/data/p443/p442-package PYTHONPATH=.; mkdir -p out/xc13 logs
nohup sh -c 'python3 xcheck442.py 13 QL 12 out/xc13 drat=/data/drat-trim/drat-trim solvers=glucose4 > logs/xcheck_N13_QL12.log 2>&1; python3 xcheck442.py 13 QL 11 out/xc13 drat=/data/drat-trim/drat-trim solvers=glucose4 > logs/xcheck_N13_QL11.log 2>&1' > /dev/null 2>&1 &
echo started $!
