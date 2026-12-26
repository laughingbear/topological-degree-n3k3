# paths for compiling with lean itself; packages are S9's ready-made Mathlib files (read only), our own output goes to S14/out
export PATH=/opt/lean/lean-4.37.1-linux/bin:$PATH LEAN_NUM_THREADS=1
S14=/home/claude/new-ways/second/S14
LP=$S14/out; for p in /home/claude/new-ways/second/S9/lean/route-1/.lake/packages/*/.lake/build/lib/lean; do LP=$LP:$p; done
export LEAN_PATH=$LP
