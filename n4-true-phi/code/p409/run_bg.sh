#!/bin/bash
# usage: p409/run_bg.sh LOGNAME cmd...   (detached)
cd "$(dirname "$0")/.."
name=$1; shift
setsid nohup "$@" > p409/out/err_$name.txt 2>&1 < /dev/null &
disown
echo started $name pid $!
