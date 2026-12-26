cd /home/claude/lean707/proj; D=/home/claude/lean707/B361/build
for f in Statement Fan Fan2 Fan3 Coord Cx Cx2 Thm1 Pad Thm2 Final; do lean StraightSph/$f.lean -o $D/StraightSph/$f.olean -i $D/StraightSph/$f.ilean > $D/$f.log 2>&1; echo "$f exit $? $(grep -c error $D/$f.log) errors $(grep -c 'declaration uses' $D/$f.log) sorry"; done; grep -h -A1 "depends on" $D/*.log; echo DONE
