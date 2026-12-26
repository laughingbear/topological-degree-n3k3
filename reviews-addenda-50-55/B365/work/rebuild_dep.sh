export PATH=/opt/lean/lean-4.37.1-linux/bin:$PATH
W=/home/claude/lean707/B365/work; export LEAN_PATH=$(cat /tmp/lp); mkdir -p $W/dep
cd /home/claude/lean707/proj
for f in TwoPolygons/Signs BelowSixth/Sign1 BelowSixth/Sign2 BelowSixth/Sign3 BelowSixth/Sign4 BelowSixth/Sign5; do
 o=$W/dep/$(basename $f).olean; lean $f.lean -o $o > $W/logs/dep_$(basename $f).log 2>&1; echo "$f exit $?  $(cmp $o .lake/build/lib/lean/$f.olean && echo identical)" >> $W/logs/dep.txt; done; echo DONE >> $W/logs/dep.txt
