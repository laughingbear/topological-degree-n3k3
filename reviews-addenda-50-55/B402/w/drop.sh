for i in $(grep '^pattern' patterns.pat | awk '{print $2}'); do echo "$i $(./w/aut 4 $i 2>/dev/null | grep round | tail -1)"; done
