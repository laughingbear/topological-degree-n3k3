export PATH=/opt/lean/lean-4.37.1-linux/bin:$PATH
W=/home/claude/lean707/B365/work
export LEAN_PATH=$W/out:$(cat /tmp/lp)
cd $W/src
for f in Statement Alg Chi RuleC Rules HJ CircleL Move Points0 Seventeen Core Points Final; do
 [ $f = Points0 ] && continue
 s=$(date +%s); lean Grid/$f.lean -o $W/out/Grid/$f.olean > $W/logs/$f.log 2>&1; echo "$f exit $? $(( $(date +%s)-s )) s" >> $W/logs/summary.txt
done
echo DONE >> $W/logs/summary.txt
