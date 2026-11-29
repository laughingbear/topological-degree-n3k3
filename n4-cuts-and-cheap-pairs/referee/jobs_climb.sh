python3 -I climb.py cheap 14 /home/claude/bundle/review-2026-11-28-night/data/maps.json S2_V14_deg15_sum86 2 420 > runs/climb_cheap14_S2.log 2>&1
python3 -I climb.py cheap 14 /home/claude/bundle/review-2026-11-28-night/data/maps.json S1_V14_deg15_sum84 3 300 > runs/climb_cheap14_S1.log 2>&1
python3 -I climb.py cut 13 6 /home/claude/bundle/review-2026-11-28-night/data/maps.json O2_V13_cuts6_deg5 4 240 > runs/climb_cut13.log 2>&1
python3 -I climb.py cut 15 6 /home/claude/bundle/review-2026-11-28-night/data/maps.json O2_V13_cuts6_deg5 5 300 > runs/climb_cut15.log 2>&1
python3 -I climb.py cut 16 6 /home/claude/bundle/review-2026-11-28-night/data/maps.json O2_V13_cuts6_deg5 6 300 > runs/climb_cut16.log 2>&1
python3 -I climb.py cheap 12 /home/claude/bundle/review-2026-11-28-night/data/maps.json C2_V12_deg9_cheap5 7 300 > runs/climb_cheap12_C2.log 2>&1
python3 -I climb.py cheap 12 /home/claude/bundle/review-2026-11-28-night/data/maps.json S3_V12_deg10_sum57 8 300 > runs/climb_cheap12_S3.log 2>&1
