while pgrep -f "xargs -P 2" >/dev/null; do sleep 5; done
MODEL=runs/model_cut_15_6_6.json timeout 1500 python3 -I q.py cut 15 6 6 >> runs/batch2.log 2>&1 || echo "TIMEOUT(1500s): cut 15 6 6" >> runs/batch2.log
MODEL=runs/model_cheap_14_15_5.json timeout 1500 python3 -I q.py cheap 14 15 5 >> runs/batch2.log 2>&1 || echo "TIMEOUT(1500s): cheap 14 15 5" >> runs/batch2.log
MODEL=runs/model_cheap_14_14_5.json timeout 1500 python3 -I q.py cheap 14 14 5 >> runs/batch2.log 2>&1 || echo "TIMEOUT(1500s): cheap 14 14 5" >> runs/batch2.log
