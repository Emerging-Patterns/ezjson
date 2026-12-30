#!/usr/bin/env bash
# old against old, and old against new, side by side: split.sh N OUT
cd "$(dirname "$0")"
./echo_srv_old 3101 >/dev/null 2>"$2.e1" & a=$!; ./echo_srv_new 3102 >/dev/null 2>"$2.e2" & b=$!
./echo_srv_old 3103 >/dev/null 2>"$2.e3" & c=$!; ./echo_srv_old 3104 >/dev/null 2>"$2.e4" & d=$!; sleep .5
(python3 split.py 3101 3103 "$1" > "$2.old") & x=$!; (python3 split.py 3104 3102 "$1" > "$2.new") & y=$!
wait $x $y; kill $a $b $c $d
echo "old against old:"; cat "$2.old"; echo "old against new:"; cat "$2.new"
