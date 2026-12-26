export PATH=/opt/lean/lean-4.37.1-linux/bin:$PATH
W=/home/claude/lean707/B365/work; export LEAN_PATH=$W/out:$(cat /tmp/lp)
MODS="Grid.Statement Grid.Alg Grid.Chi Grid.RuleC Grid.Rules Grid.HJ Grid.CircleL Grid.Move Grid.Seventeen Grid.Core Grid.Points Grid.Final TwoPolygons.Signs BelowSixth.Sign1 BelowSixth.Sign3 BelowSixth.Sign4 BelowSixth.Sign5"
for m in $MODS; do s=$(date +%s); timeout 900 leanchecker $m > $W/logs/chk_$m.log 2>&1; echo "$m exit $? $(( $(date +%s)-s ))s" >> $W/logs/replay.txt; done; echo DONE >> $W/logs/replay.txt
