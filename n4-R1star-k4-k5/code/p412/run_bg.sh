#!/bin/bash
# usage: p412/run_bg.sh LOGNAME cmd...   (detached; command line appended to p412/out/jobs412.cmd)
cd "$(dirname "$0")/.."
name=$1; shift
echo "$(date -u +%H:%M:%S)  $*   (cwd math-lab/)" >> p412/out/jobs412.cmd
setsid nohup "$@" > p412/out/err_$name.txt 2>&1 < /dev/null &
disown
echo started $name pid $!
