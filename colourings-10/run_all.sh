#!/bin/bash
# Re-run everything.  Needs: gcc, python3 with numpy, scipy, python-sat (pysat), pynauty.
# Before running, download Firsching's list into data/ (not redistributed here):
#   https://github.com/mo271/polytope-data  ->  polytopalsimplicialspheres10_4.txt.xz
#   saved as data/firsching_polytopalsimplicialspheres10_4.txt.xz
# QUICK (default): census.c on the first 3000 spheres (compared with the shipped full output) + all other checks.
# FULL=1: the whole census (about 35 CPU-minutes; split into two halves on two cores).
set -e; cd "$(dirname "$0")"; mkdir -p out; cd out; C=../code; D=../data
gcc -O2 -o census $C/census.c
python3 $C/prep.py $D/spheres10.json.gz spheres10.txt | tee prep.log
python3 $C/small.py 2>/dev/null | tee small.log
for V in 5 6 7 8 9; do echo "V=$V max |deg| all/non-degenerate: $(./census spheres$V.txt 0 1000000 $V | awk 'BEGIN{a=0;n=0}{a=($3>a)?$3:a; n=($4>n)?$4:n} END{print a, n}')  (spheres attaining 3: $(./census spheres$V.txt 0 1000000 $V | awk '$3==3' | wc -l))"; done | tee census5to9.log
if [ "$FULL" = "1" ]; then
  (./census spheres10.txt 0 123941 > c10a.txt) & (./census spheres10.txt 123941 247882 > c10b.txt) & wait
  python3 $C/post.py c10a.txt c10b.txt | tee post_rerun.log
  zcat $D/c10a.txt.gz $D/c10b.txt.gz | sort -n > shipped.txt; cat c10a.txt c10b.txt | sort -n > rerun.txt; cmp shipped.txt rerun.txt && echo "FULL census identical to shipped output"
else
  ./census spheres10.txt 0 3000 > c10_first3000.txt; zcat $D/c10a.txt.gz | head -3000 | cmp - c10_first3000.txt && echo "first 3000 spheres identical to shipped output"
fi
python3 $C/post.py $D/c10a.txt.gz $D/c10b.txt.gz $D/polytopal_indices.json | tee post.log
python3 $C/brute.py $D/spheres10.json.gz 0 198 15321 57765 101272 128691 | tee brute.log
python3 $C/uniq.py $D/examples.json | tee uniq.log      # v2: uniqueness of the top-degree maps (compare ../logs/uniq.log)
python3 $C/hulls.py $D/firsching_polytopalsimplicialspheres10_4.txt.xz $D/spheres10.json.gz polytopal_rerun.json | tee hulls.log
cmp <(python3 -c "import json;print(sorted(json.load(open('polytopal_rerun.json'))))") <(python3 -c "import json;print(sorted(json.load(open('$D/polytopal_indices.json'))))") && echo "polytopal index list identical to shipped"
python3 $C/q42nd.py $D/spheres10.json.gz nd_candidates.txt | tee q42nd.log
python3 $C/family.py $D/spheres10.json.gz $D/q42_nonpolytopal_degree2_V8.json 11 18 2>/dev/null | grep -v "so far" | tee family.log
python3 $C/verify.py $D/examples.json | tee verify.log
python3 $C/ext11.py $D/spheres10.json.gz $D/c10a.txt.gz $D/c10b.txt.gz ext11.txt 2>/dev/null | grep -v "so far" | tee ext11.log
if [ "$FULL" = "1" ]; then ./census ext11.txt 0 100000000 11 > e11.txt; else cp $D/ext11_census.txt e11.txt; fi
awk '{print $3}' e11.txt | sort -n | uniq -c | tee e11_max.log
python3 $C/v12.py ext11.txt e11.txt | head -c 400 | tee v12.log; echo
python3 $C/q3.py 16 10 20000 | tee q3.log
(cd .. && python3 code/notecheck.py . > out/notecheck.stdout && mv notecheck.log out/) && cat notecheck.stdout
# Lutz numbers (needs Lutz's 3_manifolds_10_all.txt.gz in data/; skipped if absent)
if [ -f $D/3_manifolds_10_all.txt.gz ]; then python3 $C/lutzmap.py $D/3_manifolds_10_all.txt.gz $D/spheres10.json.gz lutz_rerun.json | tee lutz.log; fi
